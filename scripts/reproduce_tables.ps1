$ErrorActionPreference = 'Stop'

$repoRoot = Split-Path -Parent $PSScriptRoot
$uid = [Guid]::NewGuid().ToString('N')
$cppPath = Join-Path $env:TEMP ("paper8_repro_" + $uid + ".cpp")
$exePath = Join-Path $env:TEMP ("paper8_repro_" + $uid + ".exe")

$cppCode = @'
#include <algorithm>
#include <cmath>
#include <complex>
#include <cstdio>
#include <cstdlib>
#include <vector>

static int mod_p(long long a, int p) {
    long long r = a % p;
    return (int)(r < 0 ? r + p : r);
}

static int mod_inv(int a, int p) {
    a = mod_p(a, p);
    int res = 1, base = a, exp = p - 2;
    while (exp > 0) {
        if (exp & 1) res = (int)((1LL * res * base) % p);
        base = (int)((1LL * base * base) % p);
        exp >>= 1;
    }
    return res;
}

static int gcd_int(int a, int b) {
    while (b not_eq 0) {
        int t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static void require_true(bool cond, const char* msg) {
    if (not cond) {
        std::fprintf(stderr, "VERIFICATION FAILURE: %s\n", msg);
        std::exit(1);
    }
}

int main() {
    const double PI = 3.14159265358979323846264338327950288;
    const int primes_all[] = {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41};
    const int primes_tab[] = {7, 11, 13, 17, 19, 23, 29, 31, 37, 41};

    // 1. Verify Theorem 1.1 (Multi-Parseval recurrence m=1,2,3) & Theorem 1.2 (Linear Shifted Kl_2)
    std::printf("=== [Theorems 1.1 & 1.2] Multi-Parseval Nyquist Sandwich & Linear Shifted Kl_2 ===\n");
    double maxErrParseval = 0.0, maxErrLinKl2 = 0.0;
    for (int p : primes_all) {
        int Y = (p - 1) / 2;
        long long L2 = 0, Ssum = 0;
        for (int n = 1; n <= Y; ++n) {
            L2 += 1LL * n * n;
            Ssum += n;
        }
        long long Ssq = Ssum * Ssum;
        require_true(0 <= Ssq && Ssq <= 1LL * Y * L2, "Cauchy-Schwarz S_sq <= Y*L2 failed");

        double E_rec = (double)L2;
        double pm = 1.0;
        for (int m = 1; m <= 3; ++m) {
            E_rec = p * E_rec - (double)Ssq;
            pm *= (double)p;
            double E_closed = (pm * (double)L2 * (p - 1.0) - (pm - 1.0) * (double)Ssq) / (p - 1.0);
            maxErrParseval = std::max(maxErrParseval, std::abs(E_rec - E_closed));
            double nyqFloor = pm * (1.0 - (double)Y / (p - 1.0)) * (double)L2;
            require_true(nyqFloor < E_closed && E_closed <= pm * (double)L2, "Nyquist sandwich failed");
        }

        std::vector<int> inv(p, 0);
        for (int x = 1; x < p; ++x) inv[x] = mod_inv(x, p);
        std::vector<double> kl2(p, 0.0);
        for (int a = 0; a < p; ++a) {
            double s = 0.0;
            for (int x = 1; x < p; ++x) {
                s += std::cos(2.0 * PI * ((x + (int)((1LL * a * inv[x]) % p)) % p) / p);
            }
            kl2[a] = s;
        }
        for (int a1 = 1; a1 < p; ++a1) {
            for (int a2 = 1; a2 < p; ++a2) {
                int b = (a1 + 2 * a2) % p;
                if (b == 0) b = 1;
                double corr = 0.0;
                for (int x = 0; x < p; ++x) {
                    int arg1 = (int)((1LL * a1 * x) % p);
                    int arg2 = mod_p(1LL * a2 * (x - b), p);
                    corr += kl2[arg1] * kl2[arg2];
                }
                double expected = (a1 == a2) ? (-(double)p) : ((double)p * kl2[mod_p(1LL * (a1 - a2) * b, p)]);
                maxErrLinKl2 = std::max(maxErrLinKl2, std::abs(corr - expected));
            }
        }
    }
    require_true(maxErrParseval < 1e-8 && maxErrLinKl2 < 1e-9, "Theorem 1.1/1.2 error tolerance exceeded");
    std::printf("  Multi-Parseval max err = %.2e | Linear Shifted Kl_2 max err = %.2e\n\n",
        maxErrParseval, maxErrLinKl2);

    // 2. Reproduce Table 1 (Exact b-first moments & degree-5 second moments across p = 5..41)
    std::printf("=== [Table 1 / Theorem 1.3] Exact P^1 First Moments & Degree-5 Second Moments ===\n");
    for (int p : primes_all) {
        int Y = (p - 1) / 2;
        long long L2 = 0, Ssum = 0;
        for (int n = 1; n <= Y; ++n) { L2 += 1LL * n * n; Ssum += n; }
        long long Ssq = Ssum * Ssum;
        double E2_ratio = ((double)p * p * L2 * (p - 1) - ((double)p * p - 1.0) * Ssq) / ((p - 1.0) * p * p * L2);

        std::vector<int> inv(p, 0);
        for (int x = 1; x < p; ++x) inv[x] = mod_inv(x, p);
        std::vector<double> kl2(p, 0.0);
        for (int a = 0; a < p; ++a) {
            double s = 0.0;
            for (int x = 1; x < p; ++x)
                s += std::cos(2.0 * PI * ((x + (int)((1LL * a * inv[x]) % p)) % p) / p);
            kl2[a] = s;
        }

        // Verify b-first moments directly on A1=1, A2=1 (diagonal) and A1=1, A2=2 (off-diagonal)
        double m1DiagNum = 0.0, m1OffNum = 0.0;
        for (int b = 1; b < p; ++b) {
            for (int u = 1; u < p; ++u) {
                if (u == b) continue;
                int umb = mod_p(u - b, p);
                m1DiagNum += kl2[inv[u]] * kl2[inv[umb]];
                m1OffNum += kl2[inv[u]] * kl2[(2LL * inv[umb]) % p];
            }
        }
        long long M1_diag = -1LL * (p - 2) * (p + 1);
        long long M1_off = p + 2;
        require_true(std::abs(m1DiagNum - (double)M1_diag) < 1e-8, "Diagonal b-first moment mismatch");
        require_true(std::abs(m1OffNum - (double)M1_off) < 1e-8, "Off-diagonal b-first moment mismatch");

        double sumF2 = 0.0;
        for (int k1 = 1; k1 < p; ++k1) {
            for (int k2 = 1; k2 < p; ++k2) {
                double s = 0.0;
                for (int w = 2; w < p; ++w)
                    s += kl2[(1LL * k1 * inv[w]) % p] * kl2[(1LL * k2 * inv[w - 1]) % p];
                sumF2 += s * s;
            }
        }
        long long M2 = 1LL * (p - 2) * (1LL*p*p*p*p - 1LL*p*p*p - 2LL*p*p - 3LL*p - 2LL);
        long long ceilM2 = 1LL * (p - 1) * (p - 1) * p * p * p;
        long long defM2 = 1LL * (p - 2) * (1LL*p*p*p + 3LL*p*p + 5LL*p + 6LL) + 8LL;
        require_true(ceilM2 - M2 == defM2 && defM2 > 0, "Sub-r^(3/2) deficit identity failed");
        require_true(std::abs(sumF2 - (double)M2) < 1e-5, "Degree-5 second moment mismatch");
        double rmsRatio = std::sqrt((double)M2) / ((p - 1.0) * std::pow((double)p, 1.5));
        if (p >= 7) {
            std::printf("  p=%2d | E2/(p^2 L2)=%.6f | M1_diag=%5lld | M1_off=%2lld | M2=%10lld | def=%7lld | RMS/p^1.5=%.6f\n",
                p, E2_ratio, M1_diag, M1_off, M2, defM2, rmsRatio);
        }
    }

    // 3. Reproduce Table 2 (Mobius P^1 Hyperbola, Gauss-Jacobi index, and 3-term dual Gram IE)
    std::printf("\n=== [Table 2 / Theorems 1.4 & 1.6(1)] Mobius Hyperbola, Gauss-Jacobi & 3-Term IE ===\n");
    for (int p : primes_tab) {
        std::vector<int> inv(p, 0);
        for (int x = 1; x < p; ++x) inv[x] = mod_inv(x, p);
        std::vector<double> kl2(p, 0.0);
        for (int a = 0; a < p; ++a) {
            double s = 0.0;
            for (int x = 1; x < p; ++x)
                s += std::cos(2.0 * PI * ((x + (int)((1LL * a * inv[x]) % p)) % p) / p);
            kl2[a] = s;
        }
        double maxNormH = 0.0, maxErrH = 0.0;
        for (int a1 = 1; a1 < p; ++a1) {
            for (int a2 = 1; a2 < p; ++a2) {
                std::complex<double> lhs(0.0, 0.0);
                for (int w = 2; w < p; ++w) {
                    int ph = (int)((1LL * a1 * inv[w] + 1LL * a2 * inv[w - 1]) % p);
                    double ang = 2.0 * PI * ph / p;
                    lhs += std::complex<double>(std::cos(ang), std::sin(ang));
                }
                int diff = mod_p(a1 - a2, p);
                double angDiff = 2.0 * PI * diff / p;
                int prod = mod_p(-1LL * a1 * a2, p);
                std::complex<double> rhs = std::complex<double>(std::cos(angDiff), std::sin(angDiff)) * kl2[prod]
                    - std::complex<double>(1.0, 0.0);
                maxErrH = std::max(maxErrH, std::abs(lhs - rhs));
                maxNormH = std::max(maxNormH, std::abs(lhs) / (2.0 * std::sqrt((double)p) + 1.0));
            }
        }
        require_true(maxErrH < 1e-12 && maxNormH <= 1.0, "Mobius hyperbola check failed");

        int g3 = gcd_int(3, p - 1);
        int kerCount = 0;
        for (int c1 = 0; c1 < p - 1; ++c1) {
            for (int c2 = 0; c2 < p - 1; ++c2) {
                int psi1 = mod_p(-2LL * c1 - c2, p - 1);
                int psi2 = mod_p(1LL * c1 + 2LL * c2, p - 1);
                if (psi1 == 0 && psi2 == 0) ++kerCount;
            }
        }
        require_true(kerCount == g3, "Gauss-Jacobi kernel index mismatch");
        int genSupp = (p - 2) - g3 - 1;
        require_true(genSupp >= p - 6 && genSupp >= 1, "Generic rho-sheaf support count failed");

        std::vector<std::vector<double>> F(p, std::vector<double>(p, 0.0));
        for (int k1 = 1; k1 < p; ++k1)
            for (int k2 = 1; k2 < p; ++k2) {
                double s = 0.0;
                for (int w = 2; w < p; ++w)
                    s += kl2[(1LL * k1 * inv[w]) % p] * kl2[(1LL * k2 * inv[w - 1]) % p];
                F[k1][k2] = s;
            }
        auto evalFi = [&](int rho, int d) -> double {
            if (d == 0) return 0.0;
            int k1 = (int)((1LL * d * inv[(1LL * rho * rho) % p]) % p);
            int k2 = (int)((1LL * rho * d) % p);
            return F[k1][k2];
        };
        double maxErrIE = 0.0;
        for (int rho1 = 1; rho1 < p; ++rho1) {
            double sum1 = 0.0;
            for (int d = 1; d < p; ++d) sum1 += evalFi(rho1, d);
            for (int rho2 = 1; rho2 < p; ++rho2) {
                if (rho1 == rho2) continue;
                double direct = 0.0;
                for (int y1 = 1; y1 < p; ++y1)
                    for (int y2 = 1; y2 < p; ++y2)
                        direct += evalFi(rho1, mod_p(1LL * rho1 * y2 - y1, p))
                                * evalFi(rho2, mod_p(1LL * rho2 * y2 - y1, p));
                double sum2 = 0.0, lineEq = 0.0, lineRat = 0.0;
                int ratio21 = (int)((1LL * rho2 * inv[rho1]) % p);
                for (int d = 1; d < p; ++d) {
                    double f1 = evalFi(rho1, d);
                    sum2 += evalFi(rho2, d);
                    lineEq += f1 * evalFi(rho2, d);
                    lineRat += f1 * evalFi(rho2, (int)((1LL * ratio21 * d) % p));
                }
                maxErrIE = std::max(maxErrIE, std::abs(direct - (sum1 * sum2 - lineEq - lineRat)));
            }
        }
        require_true(maxErrIE < 1e-6, "3-term dual Gram inclusion-exclusion mismatch");
        std::printf("  p=%2d | p-2=%2d | max|H|/(2sqrt(p)+1)=%.5f | errH=%.2e | gcd(3,p-1)=%d | genSupp=%2d | errIE=%.2e\n",
            p, p - 2, maxNormH, maxErrH, g3, genSupp, maxErrIE);
    }

    // 4. Concrete 2x3 witness 207 == 207 and Table 3 (1D rho-sheaf Frobenius Gram-trace duality)
    int M23[2][3] = {{1, 2, -1}, {3, 0, 2}};
    long long trL23 = 0, trR23 = 0;
    for (int i1 = 0; i1 < 2; ++i1)
        for (int i2 = 0; i2 < 2; ++i2) {
            long long s = 0;
            for (int j = 0; j < 3; ++j) s += M23[i1][j] * M23[i2][j];
            trL23 += s * s;
        }
    for (int j1 = 0; j1 < 3; ++j1)
        for (int j2 = 0; j2 < 3; ++j2) {
            long long s = 0;
            for (int i = 0; i < 2; ++i) s += M23[i][j1] * M23[i][j2];
            trR23 += s * s;
        }
    require_true(trL23 == 207 && trR23 == 207, "2x3 Gram witness 207 == 207 failed");

    std::printf("\n=== [Table 3 / Theorems 1.5 & 1.6] 1D rho-Sheaf Gram Duality & O(p^3.5) Off-Diag RMS ===\n");
    for (int p : primes_tab) {
        std::vector<int> inv(p, 0);
        for (int x = 1; x < p; ++x) inv[x] = mod_inv(x, p);
        std::vector<double> kl2(p, 0.0);
        for (int a = 0; a < p; ++a) {
            double s = 0.0;
            for (int x = 1; x < p; ++x)
                s += std::cos(2.0 * PI * ((x + (int)((1LL * a * inv[x]) % p)) % p) / p);
            kl2[a] = s;
        }
        std::vector<std::vector<double>> F(p, std::vector<double>(p, 0.0));
        for (int k1 = 1; k1 < p; ++k1)
            for (int k2 = 1; k2 < p; ++k2) {
                double s = 0.0;
                for (int w = 2; w < p; ++w)
                    s += kl2[(1LL * k1 * inv[w]) % p] * kl2[(1LL * k2 * inv[w - 1]) % p];
                F[k1][k2] = s;
            }
        int nRows = (p - 1) * (p - 1), nCols = p - 1;
        std::vector<std::vector<double>> M(nRows, std::vector<double>(nCols, 0.0));
        for (int y1 = 1; y1 < p; ++y1)
            for (int y2 = 1; y2 < p; ++y2) {
                int rIdx = (y1 - 1) * (p - 1) + (y2 - 1);
                for (int rho = 1; rho < p; ++rho) {
                    int d = mod_p(1LL * rho * y2 - y1, p);
                    if (d not_eq 0) {
                        int k1 = (int)((1LL * d * inv[(1LL * rho * rho) % p]) % p);
                        int k2 = (int)((1LL * rho * d) % p);
                        M[rIdx][rho - 1] = F[k1][k2];
                    }
                }
            }
        double trDual2 = 0.0, maxOffDual = 0.0;
        for (int c1 = 0; c1 < nCols; ++c1)
            for (int c2 = 0; c2 < nCols; ++c2) {
                double g = 0.0;
                for (int r = 0; r < nRows; ++r) g += M[r][c1] * M[r][c2];
                trDual2 += g * g;
                if (c1 not_eq c2) maxOffDual = std::max(maxOffDual, std::abs(g));
            }
        double trPrimal2 = 0.0, offPrimal2 = 0.0;
        for (int r1 = 0; r1 < nRows; ++r1)
            for (int r2 = 0; r2 < nRows; ++r2) {
                double g = 0.0;
                for (int c = 0; c < nCols; ++c) g += M[r1][c] * M[r2][c];
                trPrimal2 += g * g;
                if (r1 not_eq r2) offPrimal2 += g * g;
            }
        double p35 = std::pow((double)p, 3.5);
        double p4 = std::pow((double)p, 4.0);
        double rmsOff = std::sqrt(offPrimal2 / ((double)nRows * (double)(nRows - 1)));
        double relErr = std::abs(trPrimal2 - trDual2) / trDual2;
        require_true(relErr < 1e-11, "Gram-trace duality Tr((MM^T)^2) == Tr((M^T M)^2) failed");
        require_true(maxOffDual / (3.0 * p4) < 1.0 && rmsOff / p35 < 1.0, "Off-diagonal O(p^3.5) bound failed");
        std::printf("  p=%2d | %4dx%2d | Tr((M^T M)^2)=%.4e (relErr=%.2e) | maxOff/(3p^4)=%.4f | OffRMS/p^3.5=%.4f | Gain=%.2fx\n",
            p, nRows, nCols, trDual2, relErr, maxOffDual / (3.0 * p4), rmsOff / p35, p4 / rmsOff);
    }

    // 5. Extended large-prime stress test (p = 53..127) via O(p^2) 3-term inclusion-exclusion
    const int primes_ext[] = {53, 61, 73, 89, 103, 127};
    for (int p : primes_ext) {
        std::vector<int> inv(p, 0);
        for (int x = 1; x < p; ++x) inv[x] = mod_inv(x, p);
        std::vector<double> kl2(p, 0.0);
        for (int a = 0; a < p; ++a) {
            double s = 0.0;
            for (int x = 1; x < p; ++x)
                s += std::cos(2.0 * PI * ((x + (int)((1LL * a * inv[x]) % p)) % p) / p);
            kl2[a] = s;
        }
        std::vector<std::vector<double>> F(p, std::vector<double>(p, 0.0));
        for (int k1 = 1; k1 < p; ++k1)
            for (int k2 = 1; k2 < p; ++k2) {
                double s = 0.0;
                for (int w = 2; w < p; ++w)
                    s += kl2[(1LL * k1 * inv[w]) % p] * kl2[(1LL * k2 * inv[w - 1]) % p];
                F[k1][k2] = s;
            }
        auto evalFi = [&](int rho, int d) -> double {
            if (d == 0) return 0.0;
            int k1 = (int)((1LL * d * inv[(1LL * rho * rho) % p]) % p);
            int k2 = (int)((1LL * rho * d) % p);
            return F[k1][k2];
        };
        std::vector<double> colSum(p, 0.0), diagVal(p, 0.0);
        double trDual2 = 0.0;
        for (int rho = 1; rho < p; ++rho) {
            double s1 = 0.0, s2 = 0.0;
            for (int d = 1; d < p; ++d) { double v = evalFi(rho, d); s1 += v; s2 += v * v; }
            colSum[rho] = s1;
            diagVal[rho] = (p - 2.0) * s2;
            trDual2 += diagVal[rho] * diagVal[rho];
        }
        for (int r1 = 1; r1 < p; ++r1)
            for (int r2 = 1; r2 < p; ++r2) {
                if (r1 == r2) continue;
                int rat = (int)((1LL * r2 * inv[r1]) % p);
                double l1 = 0.0, l2 = 0.0;
                for (int d = 1; d < p; ++d) {
                    double f1 = evalFi(r1, d);
                    l1 += f1 * evalFi(r2, d);
                    l2 += f1 * evalFi(r2, (int)((1LL * rat * d) % p));
                }
                double g = colSum[r1] * colSum[r2] - l1 - l2;
                trDual2 += g * g;
            }
        double polyBound = std::pow((double)p, 11.0) + 8.0 * std::pow((double)p, 10.0);
        require_true(trDual2 <= polyBound, "Large-prime degree-11 fourth-moment bound failed");
    }
    return 0;
}
'@

try {
    Set-Content -LiteralPath $cppPath -Value $cppCode -Encoding ASCII
    & g++ -std=c++20 -O2 $cppPath -o $exePath
    if ($LASTEXITCODE -ne 0) {
        throw "g++ C++20 compilation failed"
    }
    & $exePath
    if ($LASTEXITCODE -ne 0) {
        throw "C++20 numerical reproduction binary exited with non-zero code"
    }
} finally {
    if (Test-Path -LiteralPath $cppPath) { Remove-Item -LiteralPath $cppPath -Force }
    if (Test-Path -LiteralPath $exePath) { Remove-Item -LiteralPath $exePath -Force }
}

Write-Output ""
Write-Output "=== [Manuscript & Lean Repository Static Audit] ==="

$texPath = Join-Path $repoRoot "paper\reciprocal_shifted_kloosterman_gram_duality.tex"
if (-not (Test-Path -LiteralPath $texPath)) {
    throw "Missing LaTeX manuscript at $texPath"
}
$texBytes = [System.IO.File]::ReadAllBytes($texPath)
$nonAsciiCount = 0
foreach ($b in $texBytes) {
    if ($b -gt 127) { $nonAsciiCount++ }
}
$texText = [System.IO.File]::ReadAllText($texPath, [System.Text.Encoding]::UTF8)
$texLines = ($texText -split "`n").Count
$braceDepth = 0
for ($i = 0; $i -lt $texText.Length; $i++) {
    $ch = $texText[$i]
    $prev = if ($i -gt 0) { $texText[$i - 1] } else { [char]0 }
    if (($ch -eq '{') -and ($prev -ne '\')) { $braceDepth++ }
    elseif (($ch -eq '}') -and ($prev -ne '\')) { $braceDepth-- }
}
$beginCount = ([regex]::Matches($texText, '\\begin\{([a-zA-Z0-9\*]+)\}')).Count
$endCount = ([regex]::Matches($texText, '\\end\{([a-zA-Z0-9\*]+)\}')).Count
$thmCount = ([regex]::Matches($texText, '\\begin\{theorem\}')).Count

Write-Output ("  LaTeX lines={0} | theorems={1} | NonASCII={2} | begin-end={3} | BraceDepth={4}" -f $texLines, $thmCount, $nonAsciiCount, ($beginCount - $endCount), $braceDepth)
if (($texLines -lt 500) -or ($thmCount -ne 6) -or ($nonAsciiCount -ne 0) -or ($beginCount -ne $endCount) -or ($braceDepth -ne 0)) {
    throw "LaTeX audit failed"
}

$leanFiles = Get-ChildItem -LiteralPath $repoRoot -Recurse -Filter "*.lean" | Where-Object {
    ($_.FullName -notmatch '\\\.lake\\') -and ($_.FullName -notmatch '\\\.build_lib\\')
}
$leanThmTotal = 0
$forbiddenTokenHits = 0
$forbiddenTokens = @('sorry', 'admit', 'native_decide', 'GoldbachStage38')
foreach ($lf in $leanFiles) {
    $txt = [System.IO.File]::ReadAllText($lf.FullName, [System.Text.Encoding]::UTF8)
    $leanThmTotal += ([regex]::Matches($txt, '(?m)^theorem\s+')).Count
    foreach ($tok in $forbiddenTokens) {
        if ($txt -match ("\b" + [regex]::Escape($tok) + "\b")) {
            Write-Output ("  Forbidden token {0} in {1}" -f $tok, $lf.Name)
            $forbiddenTokenHits++
        }
    }
    if ($lf.Name -ne 'VerifyPaper8Axioms.lean') {
        if (($txt -match '(?m)^axiom\s+') -or ($txt -match '(?m)^opaque\s+')) {
            $forbiddenTokenHits++
        }
    }
}
Write-Output ("  Lean files={0} | Lean theorems={1} | ForbiddenTokenHits={2}" -f $leanFiles.Count, $leanThmTotal, $forbiddenTokenHits)
if (($leanThmTotal -lt 50) -or ($forbiddenTokenHits -ne 0)) {
    throw "Lean static audit failed"
}

$allRepoFiles = Get-ChildItem -LiteralPath $repoRoot -Recurse -File | Where-Object {
    ($_.FullName -notmatch '\\\.git\\') -and ($_.FullName -notmatch '\\\.lake\\') -and ($_.FullName -notmatch '\\\.build_lib\\')
}
$bangCount = 0
foreach ($rf in $allRepoFiles) {
    $content = [System.IO.File]::ReadAllText($rf.FullName, [System.Text.Encoding]::UTF8)
    foreach ($ch in $content.ToCharArray()) {
        $cp = [int][char]$ch
        if (($cp -eq 33) -or ($cp -eq 65281)) {
            $bangCount++
        }
    }
}
Write-Output ("  ScannedRepoFiles={0} | BANG_COUNT={1}" -f $allRepoFiles.Count, $bangCount)
if ($bangCount -ne 0) {
    throw "Exclamation mark codepoint audit failed"
}

Write-Output "ALL PAPER 8 REPRODUCTION AND AUDIT CHECKS PASSED"
