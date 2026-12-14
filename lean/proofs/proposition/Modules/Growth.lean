import Mathlib

private theorem dyadic_growth (u : ℕ → ℕ) (u0 : u 0 = 0) (u1 : u 1 = 1)
    (even : ∀ n, 1 ≤ n → u (2 * n) = u n)
    (odd : ∀ n, 1 ≤ n → ∃ d ≤ 1, ∃ c, 1 ≤ c ∧ c ≤ 2 ∧
      ∃ a ≤ 1, u (2 * n + 1) = u n + c * u (n + d) + a) :
    (∀ n, u n ≤ n ^ 2) ∧ (∀ n, u n + 1 ≤ u (2 * n + 1)) ∧ (∀ n, u (2 * n) = u n) := by
  have parity (n : ℕ) : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
  have positive (n : ℕ) (hn : 1 ≤ n) : 1 ≤ u n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h1 : n = 1
      · simp [h1, u1]
      · have halfPos : 1 ≤ n / 2 := by omega
        have halfLt : n / 2 < n := by omega
        rcases parity n with he | ho
        · calc
            1 ≤ u (n / 2) := ih (n / 2) halfLt halfPos
            _ = u (2 * (n / 2)) := (even (n / 2) halfPos).symm
            _ = u n := congrArg u he.symm
        · obtain ⟨d, _, c, _, _, a, _, hstep⟩ := odd (n / 2) halfPos
          calc
            1 ≤ u (n / 2) := ih (n / 2) halfLt halfPos
            _ ≤ u (2 * (n / 2) + 1) := by rw [hstep]; omega
            _ = u n := congrArg u ho.symm
  have upper (n : ℕ) : u n ≤ n ^ 2 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | _ | n
      · simp [u0]
      · simp [u1]
      · let k := (n + 2) / 2
        have hk : 1 ≤ k := by dsimp [k]; omega
        have hlt : k < n + 2 := by dsimp [k]; omega
        have hkBound : u k ≤ k ^ 2 := ih k hlt
        rcases parity (n + 2) with hr | hr
        · change n + 2 = 2 * k at hr
          calc
            u (n + 2) = u (2 * k) := congrArg u hr
            _ = u k := even k hk
            _ ≤ k ^ 2 := hkBound
            _ ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left hlt.le _
        · change n + 2 = 2 * k + 1 at hr
          obtain ⟨d, hd, c, _, hc, a, ha, hstep⟩ := odd k hk
          rcases eq_or_lt_of_le hk with hOne | hLarge
          · have hTwo : u 2 = 1 := (even 1 (by decide)).trans u1
            have hNear : u (k + d) = 1 := by
              interval_cases d
              · simpa [← hOne] using u1
              · simpa [← hOne] using hTwo
            have hHere : u k = 1 := by simpa [← hOne] using u1
            have hThree : n + 2 = 3 := by omega
            calc
              u (n + 2) = u (2 * k + 1) := congrArg u hr
              _ = 1 + c * 1 + a := by rw [hstep, hHere, hNear]
              _ ≤ (n + 2) ^ 2 := by rw [hThree]; norm_num; omega
          · have hkd : k + d < n + 2 := by omega
            have hkNext : u (k + d) ≤ (k + 1) ^ 2 :=
              (ih (k + d) hkd).trans (Nat.pow_le_pow_left (by omega) _)
            calc
              u (n + 2) = u (2 * k + 1) := congrArg u hr
              _ = u k + c * u (k + d) + a := hstep
              _ ≤ k ^ 2 + 2 * (k + 1) ^ 2 + 1 := by
                gcongr
              _ ≤ (2 * k + 1) ^ 2 := by
                nlinarith [Nat.mul_le_mul_left k (show 2 ≤ k by omega)]
              _ = (n + 2) ^ 2 := congrArg (fun x : ℕ => x ^ 2) hr.symm
  refine ⟨upper, ?_, ?_⟩
  · intro n
    rcases n with _ | n
    · simp [u0, u1]
    · obtain ⟨d, _, c, hc, _, a, _, hstep⟩ := odd (n + 1) (by omega)
      have hpositive := positive (n + 1 + d) (by omega)
      have hterm : 1 ≤ c * u (n + 1 + d) := Nat.mul_pos (by omega) (by omega)
      rw [hstep]
      omega
  · intro n
    rcases n with _ | n
    · simp
    · exact even (n + 1) (by omega)

theorem indicator_stern_growth (u : ℕ → ℕ) (m : ℕ)
    (h0 : u 0 = 0) (h1 : u 1 = 1)
    (rec : ∀ n, 1 ≤ n → u (2 * n) = u n ∧
      u (2 * n + 1) = u n + u (n + (if m ∣ u n then 0 else 1))) :
    (∀ n, u n ≤ n ^ 2) ∧ (∀ n, u n + 1 ≤ u (2 * n + 1)) ∧ (∀ n, u (2 * n) = u n) := by
  apply dyadic_growth u h0 h1 (fun n hn => (rec n hn).1)
  intro n hn
  refine ⟨if m ∣ u n then 0 else 1, ?_, 1, by decide, by decide,
    0, by decide, ?_⟩
  · split <;> decide
  · simpa using (rec n hn).2

theorem dual_indicator_stern_growth (u : ℕ → ℕ)
    (h0 : u 0 = 0) (h1 : u 1 = 1)
    (rec : ∀ n, 1 ≤ n → u (2 * n) = u n ∧
      u (2 * n + 1) = u n + u (n + (1 - u n % 2))) :
    (∀ n, u n ≤ n ^ 2) ∧ (∀ n, u n + 1 ≤ u (2 * n + 1)) ∧ (∀ n, u (2 * n) = u n) := by
  apply dyadic_growth u h0 h1 (fun n hn => (rec n hn).1)
  intro n hn
  refine ⟨1 - u n % 2, by omega, 1, by decide, by decide, 0, by decide, ?_⟩
  simpa using (rec n hn).2

theorem tm_stern_growth (u : ℕ → ℕ)
    (h0 : u 0 = 0) (h1 : u 1 = 1)
    (rec : ∀ n, 1 ≤ n → u (2 * n) = u n ∧
      u (2 * n + 1) = u n + 2 * u (n + u n % 2) + 1) :
    (∀ n, u n ≤ n ^ 2) ∧ (∀ n, u n + 1 ≤ u (2 * n + 1)) ∧ (∀ n, u (2 * n) = u n) := by
  apply dyadic_growth u h0 h1 (fun n hn => (rec n hn).1)
  intro n hn
  exact ⟨u n % 2, by omega, 2, by decide, by decide, 1, by decide, (rec n hn).2⟩
