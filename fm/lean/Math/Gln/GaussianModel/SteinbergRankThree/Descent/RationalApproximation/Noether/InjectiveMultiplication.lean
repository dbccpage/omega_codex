import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.SlopeBounds
import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Noether.GeneralSubsystemSample

namespace SteinbergRankThree.Descent.Noether
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Maass.Petridis Filter Topology

section
variable {Ω : Lin} [Tensor Ω] {k K : SubField Ω} {N A G B Y₀ Y₁ : Ω.Sub Unit} {U : Set Site} {ε m t z θ Λ : ℝ} {F P M : Sys Ω}

def GrowsAt (k : SubField Ω) (ε m : ℝ) (F S S₀ W : Sys Ω) : Prop := ∀ ⦃M : Sys Ω⦄ ⦃t Λ Λ'⦄, M.Over k ⊤ → m ≤ t → 0 ≤ Λ → 0 < Λ' →
  ∃ P z, Sys.IsSub k P (M * S) ∧ Tame k F z (t * F.rank) P ∧ z ≤ ((M * (S * F)).hull k Λ' / Λ' + ε) * ((M * S).rank * F.rank) ∧
    m * (M * S).hull k Λ + (t - m) * (S₀.rank / S.rank * (M * S₀).hull k Λ) ≤
      (M * W).hull k Λ' + t * Λ * (P.rank / (M * S).rank + (M * S).hull k Λ' / Λ') + 9 * ε * Λ'

variable [Complete Ω]

theorem IsSample.growsAt (g : IsSample k U (ε * exc N A) m N A G) (h : k.Rich) (e : 0 ≤ ε) (m0 : 0 ≤ m) (w : 0 < exc N A) (p : 0 < exc Y₁ B)
    (o₀ : On Uᶜ Y₀) (o₁ : On Uᶜ Y₁) (oB : On Uᶜ B) (y₀ : k Y₀) (y₁ : k Y₁) (lY : Y₀ ≤ Y₁) :
    GrowsAt k ε m (sys N A) (sys Y₁ B) (sys Y₀ B) (sys (Y₁ ⊓ G ⊔ Y₀ ⊓ N) (B ⊔ A)) := by
  intro M t Λ Λ' o mt l l'
  have ⟨oN, oA, oG⟩ := g.on
  have rank : exc (Y₁ ⊓ G ⊔ Y₀ ⊓ N) (B ⊔ A) = exc Y₁ B * exc N A := by
    apply le_antisymm
    · rw [← excess_inf_sup_of_on_compl₂ o₁ oB (by sites) (by sites)]
      exact excess_mono₃ (sup_le (inf_le_inf_left _ g.le) (inf_le_inf_right _ lY)) le_rfl
    · rw [← g.excessEqExcess, ← excess_inf_sup_of_on_compl₂ o₁ oB (by sites) (by sites)]
      exact excess_mono₃ le_sup_left le_rfl
  obtain ⟨V, v, sub, v₀, v₁, vB⟩ := Site.exists_large ((Site.eventually_subset g.countable).and ((eventually_on Y₀).and ((eventually_on Y₁).and (eventually_on B))))
  obtain ⟨C, D, T, -, d, oC, oD, rfl⟩ := M.exists_off v
  have ⟨c, _, q⟩ := Sys.over_sys.1 o
  obtain ⟨P, z, s, tame, small, b⟩ := g.rawHull_general_subsystem_le (Y₀ := C ⊓ Y₀) (Y₁ := C ⊓ Y₁) (B := D ⊔ B) h (by positivity) m0 mt l l' (by sites) (by sites) (by sites)
    (k.inf c y₀) (k.inf c y₁) (inf_le_inf_left _ lY)
  have raw {Y E : Ω.Sub Unit} {Λ} (l : 0 ≤ Λ) (y : k Y) (oY : On V Y) (oE : On V E) :
      rawHull k Λ (C ⊓ Y) (D ⊔ E) = exc C D * exc Y E * (sys C D * sys Y E).hull k Λ := by
    rw [← rank_mul_hull (k.inf c y) l, ← sys_mul_of_disjoint d.symm oC oD oY oE]; simp
  have r : exc (C ⊓ Y₁) (D ⊔ B) = exc C D * exc Y₁ B := excess_inf_sup_of_on_compl₂ oC oD (by sites) (by sites)
  refine ⟨P, z, sys_mul_of_disjoint d.symm oC oD v₁ vB ▸ s, by simpa using tame, ?_, ?_⟩ <;> simp only [Sys.rank_mul, Sys.rank_sys]
  · rw [inf_assoc, sup_assoc, raw l'.le (k.inf y₁ g.source) (by sites) (by sites), r, ← sys_mul o₁ oB (by sites) (by sites),
      excess_inf_sup_of_on_compl₂ o₁ oB (by sites) (by sites), ← le_div_iff₀' l'] at small
    exact small.trans_eq (by field_simp)
  rw [inf_assoc, inf_assoc, sup_assoc, ← Indep.inf_sup (by sites) (by sites),
    raw l'.le (Class.sup _ (k.inf y₁ g.const) (k.inf y₀ g.source)) (by sites) (by sites), raw l y₁ v₁ vB, raw l y₀ v₀ vB, raw l'.le y₁ v₁ vB, r, rank] at b
  refine le_of_mul_le_mul_left ?_ (mul_pos (mul_pos q p) w)
  convert b using 1 <;> field_simp

theorem hull_le_of_tame (h : Tame k F z (t * F.rank) P) (p : P.Over k K) (f : F.Over k K) (o : M.Over k K) (t0 : 0 ≤ t) (l : 0 ≤ Λ)
    (small : z ≤ θ * (P.rank * F.rank)) : (M * (P * F)).hull k (t * Λ) ≤ t * ((M * P).hull k Λ + Λ * θ) := by
  obtain ⟨Y, y, e, -⟩ := Sys.exists_minimiser (p.mul o).source l
  have b := h M Y o.top y _ (mul_nonneg t0 l)
  have := o.pos; have := (Y * F).rank_nonneg
  grw [Sys.hull_le (Sys.source_mem_mul y.source f.source) (mul_nonneg t0 l), small, eq_sub_of_add_eq e.symm, (p.mul o).raw_eq_rank_mul_hull, mul_comm P M, mul_assoc M] at b
  refine le_of_mul_le_mul_left (b.trans_eq ?_) (o.mul (p.mul f)).pos
  simp only [Sys.rank_mul]; ring

end

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {X Z F S S₀ W : ∀ n, Sys (Ω n)} {i : Fin 2} {m t c l σ θ ρ Λ Λ' : ℝ}

variable (𝓕) in
def Grows (m : ℝ) (F S S₀ W : ∀ n, Sys (Ω n)) : Prop := ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, GrowsAt (𝓕.const n) ε m (F n) (S n) (S₀ n) (W n)

variable (𝓕) in
def SlopesLe (X : ∀ n, Sys (Ω n)) (i : Fin 2) (σ c : ℝ) : Prop :=
  ∀ P : ∀ n, Sys (Ω n), (∀ᶠ n in 𝓕.𝒰, (P n).IsSub (𝓕.const n) (X n) ∧ σ * (X n).rank ≤ (P n).rank) → 𝓕.Rational P ∧ 𝓕.deg P i ≤ c

theorem Grows.mul_left (g : Grows 𝓕 m F S S₀ W) (z : 𝓕.Over Z) : Grows 𝓕 m F (Z * S) (Z * S₀) (Z * W) := fun ε e => by
  filter_upwards [g ε e, z] with n g z M t Λ Λ' o mt l l'
  simpa only [Pi.mul_apply, mul_assoc, Sys.rank_mul, mul_div_mul_left _ _ z.pos.ne'] using g (o.mul z.top) mt l l'

variable [∀ n, Complete (Ω n)]

theorem SlopesLe.eventually_small (h : SlopesLe 𝓕 X i σ c) (x : 𝓕.Over X) (f : 𝓕.Box F (Pi.single i l)) (s : 0 < σ) (t0 : 0 < t) (θ0 : 0 ≤ θ)
    (lt : t * c < (1 - θ) * l) : ∀ᶠ n in 𝓕.𝒰, ∀ P z, Sys.IsSub (𝓕.const n) P (X n) → Petridis.Tame (𝓕.const n) (F n) z (t * (F n).rank) P →
      z ≤ θ * (σ * (X n).rank * (F n).rank) → P.rank < σ * (X n).rank := by
  by_contra! no
  obtain ⟨P, p⟩ := Filter.skolem.1 no
  obtain ⟨r, d⟩ := h P (p.mono fun n ⟨_, a, _, _, b⟩ => ⟨a, b⟩)
  have l0 : 0 ≤ l := by simpa using f.even.nonneg i
  have q := div_nonneg l0 t0.le
  have lo := mul_hullOver_erase_le (Finset.mem_singleton_self i) r.over f zero_le_one
  rw [Finset.erase_singleton, hullOver_empty r zero_le_one, min_self, mul_one] at lo
  have hi := le_of_tendsto_of_tendsto (tendsto_curry_hullOver {i} (r.over.mul f.even.over) (.of_forall fun _ => l0) tendsto_const_nhds)
    (((tendsto_curry_hullOver {i} r.over (.of_forall fun _ => q) tendsto_const_nhds).const_mul t).add_const (l * θ)) <|
      eventually_curry_iff.2 <| .of_forall fun T => by
    filter_upwards [p, r.over, f.even.over, T.over] with n ⟨z, _, tame, small, big⟩ p f o
    have u := T.unit_pos {i} n; have := f.pos
    grw [big] at small
    have := div_le_div_of_nonneg_right (hull_le_of_tame tame p f o t0.le (mul_nonneg q u.le) small) u.le
    rw [show t * (l / t * T.unit {i} n) = l * T.unit {i} n by field_simp] at this
    exact this.trans_eq (by field_simp)
  grw [r.hullOver_le_deg i q, d] at hi
  linarith

theorem Grows.hull_le (g : Grows 𝓕 m F S S₀ W) (f : 𝓕.Box F (Pi.single i l)) (x : 𝓕.Over S) (w : 𝓕.Over W)
    (p : Stable.Piece 𝓕 S₀ (fun n => (S₀ n).rank / (S n).rank) ρ) (slopes : ∀ᶠ T : 𝓕.Pad in 𝓕.late .univ, SlopesLe 𝓕 (T.sys * S) i σ c)
    (m0 : 0 < m) (mt : m ≤ t) (s : 0 < σ) (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1) (lt : t * c < (1 - θ) * l) (l0 : 0 ≤ Λ) (l' : 0 < Λ')
    (high : 𝓕.hull (S * F) Λ' < θ * σ * Λ') : m * 𝓕.hull S Λ + (t - m) * (ρ * 𝓕.hullOver .univ S₀ Λ) ≤ 𝓕.hull W Λ' + 2 * t * Λ * σ := by
  have t0 := m0.trans_le mt
  have lim {X Λ} (x : 𝓕.Over X) (l : 0 ≤ Λ) := hullOver_univ x l ▸ tendsto_curry_hullOver .univ x (.of_forall fun _ => l) tendsto_const_nhds
  obtain ⟨j, lo, hi⟩ := exists_between ((div_lt_iff₀ l').2 high)
  refine Degree.le_of_small (fun ε => 𝓕.hull W Λ' + (2 * t * Λ * σ + 9 * ε * Λ')) fun ε e => ?_
  refine le_of_tendsto_of_tendsto (((lim x l0).const_mul m).add ((p.tendsto_curry .univ l0).const_mul _)) ((lim w l'.le).add_const _) (eventually_curry_iff.2 ?_)
  filter_upwards [slopes, eventually_curry_iff.1 (((lim (x.mul f.even.over) l'.le).div_const Λ').eventually_le_const lo)] with T slopes high
  filter_upwards [slopes.eventually_small (T.over.mul x) f s t0 θ0 lt, high, g _ (lt_min e (sub_pos.2 hi)), T.over, x, f.even.over] with n few high g o x f
  have u := T.κ_pos n; have r := (o.mul x).pos; have := f.pos
  simp only [Pad.unit_univ, Pi.mul_apply, div_div, mul_comm (T.κ n) Λ'] at few high ⊢
  obtain ⟨P, z, sub, tame, small, b⟩ := g o.top mt (mul_nonneg l0 u.le) (mul_pos l' u)
  grw [high, min_le_right] at small
  have low : (T.sys n * S n).hull (𝓕.const n) (Λ' * T.κ n) / (Λ' * T.κ n) ≤ σ := by
    grw [Sys.hull_le_mul (𝓕.term n).rich (o.mul x).source f (mul_pos l' u).le, mul_assoc, high, hi, θ1, one_mul]
  grw [low, min_le_left, (div_le_iff₀ r).2 (few P z sub tame (by linarith)).le] at b
  convert div_le_div_of_nonneg_right b u.le using 1 <;> field_simp
  ring

end SteinbergRankThree.Descent.Noether
