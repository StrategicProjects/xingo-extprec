# Algorithm R (`sqrt(dd)`, SQRTDWtoDW, Chapter 11.2), scaled: x_h = 4^k m with
# 1 <= m < 4 (`rocq/R.v`), mx = x / 4^k, ml = x_l / 4^k. Case: rho2 exact,
# s_l underflow (the binary64 roundings of steps 2 and 3; see `rocq/R.v`).

@rnd = float<53,ne>;

m   = rnd(mx);                 # x_h = RN(x_h + x_l)
ml  = mx - m;                  # x_l
sh  = rnd(sqrt(m));            # step 1: s_h = RN(sqrt(x_h))
r1  = m - sh * sh;             # step 2: rho1 = RN(x_h - s_h^2), exact (`rocq/R.v`)
r2  = ml + r1;               # step 2: rho2 = x_l + rho1, exact (a sum of binary64 numbers below 2^-1022)
v   = r2 / (2 * sh);         # step 3: s_l = RN(v) underflows: |v| <= 2^-62, |s_l - v| <= 2^-115 after scaling

{ m in [1,4] /\ |v| <= 1b-62 /\ |sl - v| <= 1b-115
  -> sh + sl -/ sqrt(mx) in [-0x3.2p-106,0x3.2p-106]
  /\ |sl| <= 1b-50 /\ sh in [1,2] }

# One Newton step: the error is the two roundings plus (sqrt(x) - s_h)^2 / (2 s_h).
sh + sl - sqrt(mx) -> (sl - r2 / (2 * sh)) + (r2 - (ml + r1)) / (2 * sh)
                      + (sqrt(mx) - sh) * (sqrt(mx) - sh) / (2 * sh) { sh <> 0, mx >= 0 };
sqrt(mx) - sh -> (mx - m) / (sqrt(mx) + sqrt(m)) + (sqrt(m) - sh) { mx >= 0, m >= 0 };
r1 -> (sqrt(m) - sh) * (sqrt(m) + sh) { m >= 0 };

$ m in 16;
