import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ExactLattices.RealRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FineSheaves.Main

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Fine
open CategoryTheory RamanujanBound Transport Filter Topology QuaternionForms Robustness.Inner InteriorAlongRays Set
open Grand.Limit (Divisors IsConvex)
variable {P ι : Type} [Divisors P] {d K N : ℕ} {X : Summit.Model P d} {𝒰 : Ultrafilter ι} {C : ι → Inner.Cover X} {h u Z : Degs C} {x y z δ : ℝ}

theorem rank_close {L : ι → Ranks.Stage d} {σ} {M M' : ∀ i, (L i).Mod} {η s : ℝ} (rank : Ranks.IsRank 𝒰 N σ) (unit : ∀ i, (L i).κ.unit = ∅)
    (f : ∀ i, M i ⟶ M' i) (h : ∀ᶠ i in 𝒰, ∀ t ∈ Finset.Icc 1 N, isoError ((f i).app (t • (L i).h)) ≤ η ∧ len ((M' i).obj (t • (L i).h)) ≤ s) : |σ M - σ M'| ≤ N * (N * η) := by
  have fit {M : ∀ i, (L i).Mod} {s} (h : ∀ᶠ i in 𝒰, ∀ t ∈ Finset.Icc 1 N, len ((M i).obj (t • (L i).h)) ≤ s) : Ranks.IsFit 𝒰 N M :=
    ⟨s, h.mono fun i k => by simpa [Ranks.Kind.Inverts, unit] using k⟩
  exact rank.near f (fit (s := s + η) (h.mono fun i k t m => by linarith [k t m, abs_le.1 (abs_len_sub_le ((f i).app (t • (L i).h)))]))
    (fit (h.mono fun _ k t m => (k t m).2)) (h.mono fun _ k => (Finset.sum_le_card_nsmul _ _ _ (k · · |>.1)).trans_eq (by simp))

variable (X N) in
set_option maxHeartbeats 800000 in
theorem eventually_untwist [NeZero d] : ∀ᶠ K : ℕ in atTop, ∃ Λ, ∀ {ι : Type} {𝒰 : Ultrafilter ι} {C : ι → Inner.Cover X} {𝒵 σ t δ} {β : Degs C}
    {A R : ∀ i, Sub ((C i).Y.all.deg (C i).H) (C i).φ}, IsCover 𝒰 C K δ → δ ≤ 8⁻¹ → AreRanks 𝒰 C 𝒵 N σ → Suits 𝒰 C 𝒵 N t (C · |>.p) → (∀ᶠ i in 𝒰, Dom (C i).A (δ • (C i).p) (β i)) →
    (∀ i D, (A i).row D = (C i).Γ.row (D + β i) ∧ (R i).row D = (C i).Rel.row (D + β i)) →
    |σ (C · |>.p) t (fun i => (A i).sp (R i)) - σ (C · |>.p) t fun i => (C i).Γ.sp (C i).Rel| ≤ Λ * δ := by
  filter_upwards [eventually_ge_atTop (2 * N + 2 + room d 4)] with K long
  replace long : (2 * N + 2 + room d 4 : ℝ) ≤ K := mod_cast long
  obtain ⟨Λ, Λ0, m, _, quot⟩ := exists_quot K X 4
  refine ⟨N * (Λ + m), fun {_ 𝒰 C _ σ t δ β A R} cover small r suits dom rows => ?_⟩
  obtain rfl : A = fun i => shift (C i).Γ (β i) := funext fun i => Sub.ext (funext (rows i · |>.1))
  obtain rfl : R = fun i => shift (C i).Rel (β i) := funext fun i => Sub.ext (funext (rows i · |>.2))
  have inner : IsInner K δ 0 𝒰 C := ⟨cover, le_rfl, cover.pos.le, small, .of_forall fun _ _ _ => by simpa using cover.pos.le⟩
  have le {i} (k : Dom (C i).A (δ • (C i).p) (β i)) {y : ℝ} (l : 8⁻¹ ≤ y) := k.of_le (C i).ample.nef (small.trans l)
  have even := eventually_even (N := N) (α := β) (α₀ := β) (M := fun i => (C i).Γ.sp (C i).Rel) (x := 0) (η := Λ * δ) (m := m) .polar .polar zero_le_one le_rfl cover.edge (.of_nonpos (by simp))
    (dom.mono fun _ k => ⟨(le k (y := 1) (by norm_num)).congr, le k (by norm_num), le k (by norm_num)⟩) (by simp) fun am p q _ =>
      (quot am inner le_rfl (by simp) (p.mono le_rfl (by norm_num)) q (by positivity) (by linarith only [long])).mono fun i k => by
        rwa [show (C i).quot 0 = (C i).Γ.sp (C i).Rel from congrArg (fun R => (C i).Γ.sp R) (Sub.ext (funext fun D => by simp))] at k
  have twist := r.twist (fun _ => le_rfl) isFixed_p suits (mul_pos Λ0 cover.pos) ⟨cover.pos.le, small⟩ (dom.and even)
  have same := rank_close (η := 0) (s := m) (r.rank isFixed_p suits) (fun _ => rfl) (fun i => (nonempty_shift (C i).finite (C i).Rel (β i)).some.hom)
    (even.mono fun i k _ n => ⟨(isoError_of_isIso _).le, (k.len (C i).ample n).2⟩)
  exact (abs_sub_le ..).trans ((add_le_add same twist).trans_eq (by ring))

noncomputable abbrev offset (u Z : Degs C) (a y z : ℝ) : Degs C := fun i => (z - y) • (u i - Z i) + (a - z) • ((C i).q - Z i - (C i).e)

variable (𝒰 C) in
structure IsTurned (x : ℝ) (h u Z : Degs C) : Prop where
  pos : 0 < x
  ample (i : ι) : IsAmple (C i).A (h i)
  flat (i : ι) : Dom (C i).A 0 (h i - u i)
  unit (i : ι) : Dom (C i).A 0 ((C i).q - Z i - (C i).e)
  close : ∀ v ∈ [(C · |>.p), u], Close 𝒰 C x (C · |>.q) v
  edge : Slight 𝒰 C fun i => -(C i).e.1
  base (i : ι) : Dom (C i).A ((2 : ℝ) • h i) (Z i)

theorem dom_smul {C : Inner.Cover X} {p a : Deg C.H} {k : ℝ} (h : Dom C.A (k • p) a) (y : ℝ) : Dom C.A ((|y| * k) • p) (y • a) := by
  obtain z | z := le_total 0 y
  · rw [abs_of_nonneg z]; exact ⟨mem_of_eq_of_mem (by module) (C.A.nef.smul_mem z h.1), mem_of_eq_of_mem (by module) (C.A.nef.smul_mem z h.2)⟩
  rw [abs_of_nonpos z]; exact ⟨mem_of_eq_of_mem (by module) (C.A.nef.smul_mem (neg_nonneg.2 z) h.2), mem_of_eq_of_mem (by module) (C.A.nef.smul_mem (neg_nonneg.2 z) h.1)⟩

theorem IsTurned.aimed (r : IsTurned 𝒰 C x h u Z) (a : ℝ) {θ ε k : ℝ} (small : δ ≤ 32⁻¹) (θ0 : 0 ≤ θ) (ε0 : 0 ≤ ε) (one : 1 ≤ k) (le : 3 * |z - y| + θ * k + 2 * ε ≤ δ)
    (fixed : ∀ᶠ i in 𝒰, Dom (C i).A (k • h i) (C i).p) :
    IsAimed 𝒰 C δ x h u (fun i => offset u Z a y z i - (θ • (C i).p + ε • Z i)) fun i => offset (C · |>.q) Z a y z i - (θ • (C i).q + ε • Z i) := by
  have := abs_nonneg (z - y); have := le_mul_of_one_le_right θ0 one
  refine ⟨r.pos, small, r.ample, r.flat, r.close _ (by simp), fixed.mono fun i fixed => ?_, ?_⟩
  · have unit {p} := dom_smul (k := 0) (p := p) (r.unit i).congr (a := (C i).q - Z i - (C i).e) (a - z)
    have fibre : Dom (C i).A ((3 : ℝ) • h i) (u i - Z i) := (((Dom.refl (r.ample i).nef).sub (r.flat i)).sub (r.base i)).congr
    have edge : Dom (C i).A (C i).q (C i).e := ⟨add_mem (C i).q_nef (C i).e_nef, (C i).e_le⟩
    have own : Dom (C i).A ((1 : ℝ) • (C i).q) ((C i).q - Z i) := (edge.add (r.unit i)).congr
    have all : Dom (C i).A ((1 : ℝ) • (C i).q) (C i).q := (Dom.refl (C i).q_nef).congr
    have base : Dom (C i).A ((2 : ℝ) • (C i).q) (Z i) := (all.sub own).congr
    have first : Dom (C i).A ((|z - y| * 3 + |θ| * k + |ε| * 2) • h i) (offset u Z a y z i - (θ • (C i).p + ε • Z i)) :=
      (((dom_smul fibre (z - y)).add (unit (p := h i))).sub ((dom_smul fixed θ).add (dom_smul (r.base i) ε))).congr
    have second : Dom (C i).A ((|z - y| + |θ| + |ε| * 2) • (C i).q) (offset (C · |>.q) Z a y z i - (θ • (C i).q + ε • Z i)) :=
      (((dom_smul own (z - y)).add (unit (p := h i))).sub ((dom_smul all θ).add (dom_smul base ε))).congr
    rw [abs_of_nonneg θ0, abs_of_nonneg ε0] at first second
    exact ⟨first.of_le (r.ample i).nef (by linarith), second.of_le (C i).q_nef (by linarith)⟩
  refine ((((r.close u (by simp)).abs₀.smul (abs_nonneg (z - y))).add ((r.close (C · |>.p) (by simp)).abs₀.smul θ0)).add
    (r.edge.smul (x := (1 - |z - y| - θ) * x) (mul_nonneg (by linarith) r.pos.le))).le fun i v => ?_
  have := abs_sub ((z - y) * ((u i).1 v - (C i).q.1 v)) (θ * ((C i).p.1 v - (C i).q.1 v))
  rw [abs_mul, abs_mul, abs_of_nonneg θ0] at this
  refine (sub_le_sub_right (le_of_eq_of_le (congrArg abs ?_) this) _).trans_eq ?_ <;> dsimp <;> ring

end FormsAsCovers.Summit.Robustness.Fine
