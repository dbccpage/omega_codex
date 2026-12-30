import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.Equations.PowerOrders
import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.Equations.CellEquations
import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.RationalFormula.Main

noncomputable section

namespace SteinbergForms

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Cell Thick Function

variable {G : DimGroup} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn]
  {𝓕 : Functions G Φ E Fn} {𝒯 : Set (Fn.Sub Unit)} {q : Eqns Fn} {s t χ : Width} {c d : ℝ} {Y A : Fn.Sub Unit}

theorem Thick.eq_one {p : ℝ → Prop} (z : 0 < c) (h : ∀ x, p x → c ≤ x ∧ p (x * x) ∧ p x⁻¹) (k : p d) : d = 1 := by
  have one {x} (k : p x) : 1 ≤ x := not_lt.1 fun l => by
    obtain ⟨n, small⟩ := exists_pow_lt_of_lt_one z l
    have pow (n : ℕ) : p (x ^ 2 ^ n) := n.rec (by simpa) fun n i => by rw [pow_succ, pow_mul, sq]; exact (h _ i).2.1
    exact small.not_ge ((h _ (pow n)).1.trans (pow_le_pow_of_le_one (z.le.trans (h x k).1) l.le n.lt_two_pow_self.le))
  exact ((one_le_inv₀ (one_pos.trans_le (one k))).1 (one (h d k).2.2)).antisymm (one k)

namespace Functions

def Realisation.fails (ρ : 𝓕.Realisation) (t : Width) (Y A : Fn.Sub Unit) : ℝ := limsup (ρ.v.acts · (ρ.emb Y) (ρ.emb A)) (G.plateau t)

theorem Realisation.fails_le_iff (ρ : 𝓕.Realisation) (p : t.Pos) : ρ.fails t Y A ≤ c ↔ ∀ d > c, ∀ᶠ ψ in G.plateau t, ρ.v.acts ψ (ρ.emb Y) (ρ.emb A) ≤ d :=
  limsup_le_iff' (isCoboundedUnder_le_of_le _ fun _ => ρ.v.acts_nonneg ..)
    (isBoundedUnder_of_eventually_le ((ρ.S.plateau_isCell p).mono fun _ e => ρ.v.acts_le_excess e (ρ.mem A) (Class.top _) le_top))

theorem Realisation.fails_le (ρ : 𝓕.Realisation) (p : t.Pos) (h : ∀ᶠ ψ in G.plateau t, ρ.v.acts ψ (ρ.emb Y) (ρ.emb A) ≤ c) : ρ.fails t Y A ≤ c :=
  (ρ.fails_le_iff p).2 fun _ l => h.mono fun _ => l.le.trans'

theorem Family.HasApproximations.fails_eq {R : 𝓕.Family} (h : R.HasApproximations t) (p : t.Pos) (j k) :
    (R.ρ j).fails ((R.τ j).scale * t) = (R.ρ k).fails ((R.τ k).scale * t) := by
  have le j k Y A : (R.ρ j).fails ((R.τ j).scale * t) Y A ≤ (R.ρ k).fails ((R.τ k).scale * t) Y A := le_of_forall_pos_le_add fun ε e => by
    have e := div_pos e three_pos
    obtain ⟨U, c, y, a⟩ := Sys.exists_sites Y A
    have back := (R.τ j)⁻¹.tendsto_app_plateau (t := (R.τ j).scale * t)
    rw [Scaling.inv_scale, (R.τ j).scale_pos.isUnit.inv_mul_cancel_left] at back
    refine (R.ρ j).fails_le ((R.τ j).scale_pos.mul p) ((back.eventually ((h A _ e).and ((R.τ k).tendsto_app_plateau.eventually
      (((R.ρ k).fails_le_iff (Y := Y) (A := A) ((R.τ k).scale_pos.mul p)).1 le_rfl _ (lt_add_of_pos_right _ e))))).mono fun ψ ⟨h, l⟩ => ?_)
    obtain ⟨B, b, -, h⟩ := h U c a
    replace h i := abs_le.1 ((R.emb i).excess_hom_eq Y B ▸ h i _ ((R.emb i).on y))
    have x := (h j).2
    rw [← Scaling.mul_app, mul_inv_cancel, Scaling.one_app] at x
    linarith [(h k).1]
  exact le_antisymm (le j k) (le k j)

variable [IsRich E]

theorem Family.Jumps.hasImitations {R : 𝓕.Family} (h : R.Jumps t) (p : t.Pos) (m : R.Matched) (k : ∀ i, (R.ρ i).Obeys 𝒯) : R.HasApproximations t :=
  have b := (k R.nonempty.some).balls
  have r i := (k i).rates
  Thick.hasImitations R r b (R.hasPads r b fun i => (k i).corrects) p (R.hasIsolation r b p (hasEquations m h p fun i => (k i).isotropic))

namespace Realisation

variable (ρ ρ' : 𝓕.Realisation)

def pair (p : χ.Pos) : 𝓕.Family where
  I := Bool
  ρ b := cond b ρ' ρ
  τ b := cond b ⟨χ, ρ.aut.symm.trans ρ'.aut, p, ρ'.preserving.comp (ρ.preserving.symm ρ.aut.toHomeomorph.toMeasurableEquiv)⟩ 1

theorem matched_pair (p : χ.Pos) : (ρ.pair ρ' p).Matched := ⟨ρ.aut.symm, fun | false, g => ρ.aut.apply_symm_apply g | true, _ => rfl⟩

variable {ρ ρ'} (h : ρ.HasOrders q) (h' : ρ'.HasOrders q)
include h h'

theorem jumps_pair (p : s.Pos) (z : χ.Pos) (e : χ * ρ.order q s = ρ'.order q s) : (ρ.pair ρ' z).Jumps (ρ.order q s) :=
  Family.jumps _ (q := q) (fun | false => h | true => h') p fun | false => one_mul _ | true => e

variable (k : ρ.Obeys 𝒯) (k' : ρ'.Obeys 𝒯)
include k k'

theorem imitations_pair (p : s.Pos) (z : χ.Pos) (e : χ * ρ.order q s = ρ'.order q s) : (ρ.pair ρ' z).HasApproximations (ρ.order q s) :=
  (jumps_pair h h' p z e).hasImitations (𝒯 := 𝒯) (h.pos p) (ρ.matched_pair ρ' z) fun | false => k | true => k'

theorem fails_order (p : s.Pos) : ρ.fails (ρ.order q s) = ρ'.fails (ρ'.order q s) := by
  have e := (h.pos p).isUnit.div_mul_cancel (ρ'.order q s)
  exact (congrArg _ (one_mul _).symm).trans (((imitations_pair h h' k k' p ((h'.pos p).div (h.pos p)) e).fails_eq (h.pos p) false true).trans (congrArg _ e))

theorem size_order {r} (p : s.Pos) (l : c < d) (x : ∀ᶠ ψ in G.plateau (ρ.order q s), ρ.size r ψ ≤ c * ψ.area) :
    ∀ᶠ ψ in G.plateau (ρ'.order q s), ρ'.size r ψ ≤ d * ψ.area :=
  (ρ'.plateau_size_le r (h'.pos p)).2 <| (ρ'.fails_le_iff (h'.pos p)).1 (fails_order h h' k k' p ▸ ρ.fails_le (h.pos p) ((ρ.plateau_size_le r (h.pos p)).1 x)) _
    (mul_lt_mul_of_pos_right l r.pos)

theorem vol_order_le (p : s.Pos) : ∀ᶠ t in atTop, G.vol (ρ'.order q s) / G.vol (ρ'.order q t) ≤ G.vol (ρ.order q s) / G.vol (ρ.order q t) := by
  have large {ρ : 𝓕.Realisation} (h : ρ.HasOrders q) : ∀ᶠ t in atTop, ∀ i, ρ.order q s i < ρ.order q t i := by
    obtain ⟨θ, z, _, b⟩ := h.bounds
    filter_upwards [Width.eventually_pos, eventually_ge_atTop fun i => (ρ.order q s i + 1) / θ] with t p l i
    linarith [(b t p i).1, (div_le_iff₀ z).1 (l i)]
  filter_upwards [Width.eventually_pos, large h, large h'] with t z l l'
  refine le_of_forall_pos_le_add fun ε e => ?_
  have v := G.vol_pos (h.pos z); have v' := G.vol_pos (h'.pos z)
  obtain ⟨r, holds, cuts⟩ := (jumps_pair h h' p ((h'.pos p).div (h.pos p)) ((h.pos p).isUnit.div_mul_cancel _)).exists_ideal (k := false) (h.pos p) k.isotropic
    (@Ultrafilter.of_le _ _ (SteinbergRankThree.plateau_neBot one_pos))
    (fun i => (one_mul _).trans_lt (l i)) (ε := min (ε / 8) (ε / 4 * G.vol (ρ.order q t))) (by positivity)
  have x := size_order h h' k k' p (d := ε / 4) (inf_lt_of_left_lt (by linarith)) (one_mul (ρ.order q s) ▸ holds false)
  have y := size_order h' h k' k (r := r) z (lt_add_of_pos_right (1 - G.vol (ρ'.order q s) / G.vol (ρ'.order q t) + ε / 4) (half_pos e)) <| eventually_plateau.2 <| by
    filter_upwards [eventually_plateau.1 x, eventually_plateau.1 (ρ'.S.plateau_isCell (h'.pos z))] with f x c
    have le := scale_le_scale (l' · |>.le) (cube f)
    grw [area_mono le] at x
    grw [(ρ'.size_mono r c.1 le).2, x, area_scale (h'.pos z), area_scale (h'.pos p)]; exact le_of_eq (by field)
  obtain ⟨f, (a : (_ - G.vol (1 * _) - _) * _ ≤ ρ.size r _), b, c⟩ := 
    (cuts.and (@Ultrafilter.of_le _ _ (SteinbergRankThree.plateau_neBot one_pos) _ (eventually_plateau.1 (y.and (ρ.S.plateau_isCell (h.pos z)))))).exists
  have := (cube f).area_nonneg
  grw [one_mul, min_le_right, b] at a
  refine le_of_mul_le_mul_right ?_ c.pos
  rw [area_scale (h.pos z)] at a ⊢
  linear_combination (norm := (apply le_of_eq; field)) a

theorem order_div (p : s.Pos) : ρ'.order q s / ρ.order q s = ρ'.order q 1 / ρ.order q 1 := by
  have pos {s : Width} (p : s.Pos) := (h'.pos p).div (h.pos p)
  have vol {s : Width} (p : s.Pos) : ∀ᶠ t in atTop, G.vol (ρ'.order q s / ρ.order q s) = G.vol (ρ'.order q t / ρ.order q t) := by
    filter_upwards [vol_order_le h h' k k' p, vol_order_le h' h k' k p, Width.eventually_pos] with t x y z
    rw [G.vol_div, G.vol_div]
    exact (div_eq_div_iff_div_eq_div' (G.vol_pos (h'.pos z)).ne' (G.vol_pos (h.pos p)).ne').1 (x.antisymm y)
  ext i
  obtain ⟨t, x, y⟩ := ((vol (pos_update (p i) one_pos i)).and (vol Width.pos_one)).exists
  rw [← y, DimGroup.vol, DimGroup.vol, Fin.prod_univ_two, Fin.prod_univ_two] at x
  refine (pow_left_inj₀ (pos p i).le (pos Width.pos_one i).le G.m_pos.ne').1 ?_
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  exacts [mul_right_cancel₀ (pow_pos (pos Width.pos_one 1) _).ne' x, mul_left_cancel₀ (pow_pos (pos Width.pos_one 0) _).ne' x]

omit h' k' in
theorem order_eq (p : s.Pos) : ρ.order q s = ρ.order q 1 * s := funext fun i => by
  obtain ⟨θ, z, _, b⟩ := h.bounds
  have o := h.pos Width.pos_one i
  have mul {s u : Width} (p : s.Pos) (z : u.Pos) : ρ.order q (s * u) i = ρ.order q u i / ρ.order q 1 i * ρ.order q s i := by
    have x := order_div h (h.conj z) k (k.conj _) p
    rw [ρ.order_conj q z p, ρ.order_conj q z Width.pos_one, one_mul] at x
    exact (div_eq_iff (h.pos p i).ne').1 (congrFun x i)
  refine eq_of_div_eq_one (eq_one (p := fun x => ∃ s : Width, s.Pos ∧ ρ.order q s i / (ρ.order q 1 i * s i) = x) (div_pos z o) ?_ ⟨s, p, rfl⟩)
  rintro _ ⟨s, p, rfl⟩
  have := p i; have := h.pos p i
  refine ⟨by grw [← (b s p i).1]; exact le_of_eq (by field), ⟨_, p.mul p, by rw [mul p p, Pi.mul_apply]; field⟩, _, p.inv, ?_⟩
  have x := mul p p.inv
  rw [p.isUnit.mul_inv_cancel] at x
  rw [Pi.inv_apply]; field_simp at x ⊢; linarith

end Realisation

end Functions

end SteinbergForms
