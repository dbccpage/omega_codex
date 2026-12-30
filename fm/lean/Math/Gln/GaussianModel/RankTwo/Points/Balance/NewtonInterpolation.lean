import Gln.GaussianModel.RankTwo.MainComponent.Grid.ExplicitRing
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Length

noncomputable section
namespace RankTwoForms.Points.Balance
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Component
open GaussianFoundations.Laurent (Op)
open Module (End)

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {S : Set Site} {D I I' U Y Y' Z Z' : K.Mod Unit} {J : K.Sub Unit} {f e : Op K} {k u : ℝ}

def app : Op K →+* End ℤ (Unit → (Data.lin K).M) where
  toFun f := (AddMonoidHom.compLeft (Op.mapHom sub f) Unit).toIntLinearMap
  map_one' := by rw [_root_.map_one]; rfl
  map_mul' _ _ := by rw [map_mul]; rfl
  map_zero' := by rw [map_zero]; rfl
  map_add' _ _ := by rw [map_add]; rfl

theorem rel_sub_graph {x y} : (sub f.graph).Rel x y ↔ app f x = y := by rw [← Op.graph_map, Op.rel_graph, Laurent.unit_fun_eq]; rfl

theorem mem_opImage {y} : y ∈ opImage f Y ↔ ∃ x ∈ Y, app f x = y := by simp [opImage, rel_sub_graph]

theorem opImage_le_iff : opImage f Y ≤ D ↔ ∀ x ∈ Y, app f x ∈ D :=
  ⟨fun h x m => h (mem_opImage.2 ⟨x, m, rfl⟩), fun h _ m => let ⟨x, m, e⟩ := mem_opImage.1 m; e ▸ h x m⟩

theorem opImage_mono (h : Y ≤ D) : opImage f Y ≤ opImage f D := relImage_mono le_rfl h

theorem opImage_eq_mul (h : Apart Y (sub f.graph)) : opImage f Y = opImage f (ball 0) * Y := by
  have : f.graph.relImage (span Y) ≤ span Y := fun y m => by
    obtain ⟨x, m, e⟩ := mem_relImage.1 m
    convert Op.apply_mem (x := f) (by sites) m; exact (Op.rel_graph.1 e).symm
  rw [mul_comm, mul_eq_smul, opImage, opImage, smul_relImage]
  simpa using! (opImage_mono (le_sub_span Y)).trans (by simpa [opImage] using sub_le_sub_iff_le.2 this : opImage f _ ≤ sub (span Y))

theorem len_opImage (w : opImage f Y ≲ D) : len (opImage f Y) D = len Y ((sub f.graph).relPreimage D) := by
  let G := Y.comap .fst ⊓ sub f.graph
  have a : G.map .snd = opImage f Y := by rfl
  have b : G.map .fst = Y := by ext x; rw [mem_map_fst]; have := @rel_sub_graph _ _ _ f; simp_all [G, Lin.Sub.Rel]
  have c : G ⊓ D.comap .snd = G ⊓ ((sub f.graph).relPreimage D).comap .fst := by
    ext x; obtain ⟨x, y, rfl⟩ : ∃ a b, x = Sum.elim a b := ⟨_, _, (Sum.elim_comp_inl_inr x).symm⟩
    have := @rel_sub_graph _ _ _ f; simp_all [G, Lin.Sub.Rel]
  have v : G ≲ ((sub f.graph).relPreimage D).comap .fst := by
    have : G ≲ G ⊓ D.comap .snd := by have := map_within_iff.1 (a ▸ w); within
    rw [c] at this; within
  rw [← a, len_map _ _ _ (a ▸ w), len_congr_right c, ← len_map _ _ _ (map_within_iff.2 v), b]

theorem mul_le_sup (h : I ≤ I' ⊔ sub J) (y : Lies Sᶜ Y) (i : Lies S I := by sites) (i' : Lies S I' := by sites) (j : On S J := by sites) :
    I * Y ≤ I' * Y ⊔ sub J := by
  refine (mul_le_mul_of_apart h le_rfl).trans ?_
  rw [sup_mul_eq, sub_mul_eq]; gcongr; exact inf_le_left

theorem lies_opImage (o : On S f.graph) : Lies S (opImage f (ball 0)) := by unfold opImage; sites

theorem len_sup_jets (j : On S J) (y : Lies Sᶜ Y) (z : Lies Sᶜ Z) (v : Y ≲ Z) : len Y (Z ⊔ sub J) = exc ⊤ J * len Y Z := by
  have h := len_mul_right (lat ⊤ ⊔ sub J) Y Z
  rw [lat_sup_sub, lat_top, sup_mul_eq, sup_mul_eq] at h
  simp only [ball_mul_eq, twist_zero, sub_mul_eq] at h
  rw [← h, len_sup_of_le (le_sup_of_le_right (sub_le_sub_iff_le.2 (inf_le_inf_left _ v.span_le))), Hom.map_inf, ← sup_inf_assoc_of_le _ (le_sub_span Z),
    len_inf_of_le (span_le_iff.1 v.span_le)]

theorem sum_le_len {α : Type*} {ι : Type} [Finite ι] {U : K.Mod ι} (s : Finset α) {T E : α → K.Mod ι} (v : ∀ a, U ≲ T a)
    (h : ∀ a ∈ s, ∃ X ≤ U, E a ≤ X ⊔ T a ∧ ∀ b ∈ s, b ≠ a → X ≤ T b) : ∑ a ∈ s, len (E a) (T a) ≤ len U (s.inf T) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s n ih =>
    obtain ⟨X, l, e, z⟩ := h a (mem_cons_self ..)
    have := v a
    have : U ≲ s.inf T := by simp [v]
    rw [sum_cons, inf_cons, inf_comm, len_inf_eq U (s.inf T) (T a), add_comm]
    refine add_le_add (ih fun b m => (h b (mem_cons_of_mem m)).imp fun X h => ⟨h.1, h.2.1, fun c m => h.2.2 c (mem_cons_of_mem m)⟩) ?_
    refine (len_mono_left e _).trans ?_
    rw [len_sup]; exact len_mono_left (le_inf l (Finset.le_inf fun b m => z b (mem_cons_of_mem m) (by rintro rfl; exact n m))) _

def gap (A : P → K.Sub Unit) (Y Z : K.Mod Unit) (z : P) : ℝ := len Y (Z ⊔ sub (A z))

variable (K P) in
structure Net where
  (ρ γ : Axis)
  sites : Set Site
  μ : ℝ
  pos : 0 < μ
  cone : Cone K ρ γ sites μ
  pt : ρ → γ → P

theorem mass_nonneg (a : Axis) (s) : 0 ≤ a.mass s := mul_nonneg (Nat.cast_nonneg _) a.pos.le

theorem mass_mono {a : Axis} {s t : Finset a} (h : s ⊆ t) : a.mass s ≤ a.mass t := by have := a.pos; unfold Axis.mass; gcongr

namespace Net
variable (x : Net K P) (A : P → K.Sub Unit) (Y Z : K.Mod Unit) (r : x.ρ) (s : Finset x.ρ) (t : Finset x.γ)

@[reducible] def swap : Net K P := ⟨x.γ, x.ρ, x.sites, x.μ, x.pos, x.cone.swap, fun c r => x.pt r c⟩

def cell (c : x.γ) : K.Mod Unit := Z ⊔ sub (A (x.pt r c)) ⊔ sub (x.cone.ker r c)

def row : K.Mod Unit := t.inf (x.cell A Z r)

def van : K.Mod Unit := s.inf (x.row A Z · t)

def rowLen : ℝ := x.γ.ε / x.μ * len Y (x.row A Z r t)

def total (g : P → ℝ) (r : x.ρ) (t : Finset x.γ) : ℝ := x.γ.ε * ∑ c ∈ t, g (x.pt r c)

theorem van_swap : x.swap.van A Z t s = x.van A Z s t := Finset.inf_comm ..

theorem le_cell (c) : Z ≤ x.cell A Z r c := le_sup_of_le_left le_sup_left

theorem le_row : Z ≤ x.row A Z r t := Finset.le_inf fun _ _ => x.le_cell ..

theorem le_van : Z ≤ x.van A Z s t := Finset.le_inf fun _ _ => x.le_row ..

theorem unit_pos : 0 < x.γ.ε / x.μ := div_pos x.γ.pos x.pos

theorem rowLen_nonneg : 0 ≤ x.rowLen A Y Z r t := mul_nonneg x.unit_pos.le (len_nonneg ..)

variable {A Y Z r s t} {t₀ t₁ : Finset x.γ} {c : x.γ}

theorem row_mono (h : Z ≤ Z') (i : t₀ ⊆ t) : x.row A Z r t ≤ x.row A Z' r t₀ :=
  (Finset.inf_mono i).trans (inf_mono_fun fun _ _ => by unfold cell; gcongr)

theorem van_mono {s₀} (h : Z ≤ Z') (i : s₀ ⊆ s) (j : t₀ ⊆ t) : x.van A Z s t ≤ x.van A Z' s₀ t₀ :=
  (Finset.inf_mono i).trans (inf_mono_fun fun _ _ => x.row_mono h j)

theorem twist_row (u) : twist u (x.row A Z r t) = x.row A (twist u Z) r t := by
  unfold row; induction t using Finset.cons_induction <;> simp_all [cell, -cons_eq_insert]

theorem twist_van (u) : twist u (x.van A Z s t) = x.van A (twist u Z) s t := by
  unfold van; induction s using Finset.cons_induction <;> simp_all [twist_row, -cons_eq_insert]

theorem rowLen_twist (u) (v : Y ≲ Z := by within) : x.rowLen A (twist u Y) (twist u Z) r t = x.rowLen A Y Z r t := by
  rw [rowLen, ← twist_row, len_twist _ _ _ (v.trans_le (x.le_row ..)), rowLen]

theorem rowLen_mono (l : Y' ≤ Y) (h : Z ≤ Z') (i : t₀ ⊆ t) (v : Y ≲ Z := by within) : x.rowLen A Y' Z' r t₀ ≤ x.rowLen A Y Z r t :=
  mul_le_mul_of_nonneg_left (len_mono l (x.row_mono h i) (v.trans_le (x.le_row ..))) x.unit_pos.le

theorem rowLen_split (h : Z ≤ Z') (i : t₀ ⊆ t) (v : Y ≲ Z := by within) :
    x.rowLen A Y Z r t = x.rowLen A Y Z' r t₀ + x.rowLen A (Y ⊓ x.row A Z' r t₀) Z r t := by
  rw [rowLen, len_eq_of_le_right Y (x.row_mono h i) (v.trans_le (x.le_row ..)), mul_add]; rfl

theorem rowLen_le_sum (v : Y ≲ Z) : x.rowLen A Y Z r t ≤ ∑ c ∈ t, x.γ.ε / x.μ * len Y (x.cell A Z r c) := by
  rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (len_finsetInf_le _ _ _ fun _ _ => v.trans_le (x.le_cell ..)) x.unit_pos.le

theorem rowLen_le_mass (p : 0 ≤ k) (h : twist k Y ≤ Z) (b : Y ≲ ball 0) : x.rowLen A Y Z r t ≤ x.γ.mass t * k := by
  refine (x.rowLen_le_sum ⟨k, h⟩).trans ((sum_le_card_nsmul _ _ (x.γ.ε / x.μ * (k * x.μ)) fun c _ => ?_).trans_eq ?_)
  · refine mul_le_mul_of_nonneg_left ((len_mono (Y := Y ⊔ sub (x.cone.ker r c)) (Z := twist k (Y ⊔ sub (x.cone.ker r c))) le_sup_left ?_
      (within_twist ..)).trans ?_) x.unit_pos.le
    · simpa only [Hom.map_sup, twist_sub, cell] using sup_le_sup_right (le_sup_of_le_left h) _
    · rw [len_twist_eq_fibreRank _ p, fibreRank_sup_sub _ _ b]
      exact mul_le_mul_of_nonneg_left (le_of_le_of_eq (by gcongr; exact le_top) (x.cone.exc_ker r c)) p
  · have := x.pos; rw [nsmul_eq_mul, Axis.mass]; field_simp

def times (t : Finset x.γ) (u : ℝ) (Y : K.Mod Unit) : K.Mod Unit := opImage (x.cone.eqn ∅ t u) Y

section
variable (m : x.γ.mass t ≤ u) (y : Lies x.sitesᶜ Y)
include m

theorem mass_empty_le : x.ρ.mass ∅ ≤ u := by simpa [Axis.mass] using (mass_nonneg ..).trans m

theorem isFunction : IsFunction x.sites x.cone.ker (x.cone.eqn ∅ t u) := x.cone.isFunction (x.mass_empty_le m) m

include y

omit m in
theorem image_le (h : IsFunction x.sites x.cone.ker f) : opImage f Y ≤ Y := by
  have o := h.on; have := lies_opImage o
  rw [opImage_eq_mul (by sites)]; simpa using mul_le_mul_of_apart h.integral (le_refl Y)

theorem times_le : x.times t u Y ≤ Y := x.image_le y (x.isFunction m)

theorem times_sup (r c) : x.times t u Y ⊔ sub (x.cone.ker r c) = (if c ∈ t then ⊥ else twist u Y) ⊔ sub (x.cone.ker r c) := by
  have o := (x.isFunction m).on; have := lies_opImage o; have := x.cone.on_ker r c
  have v := x.cone.value (x.mass_empty_le m) m r c
  simp only [notMem_empty, false_or] at v
  have : Lies x.sites (if c ∈ t then ⊥ else ball u : K.Mod Unit) := by split_ifs <;> sites
  have e : (if c ∈ t then ⊥ else twist u Y) = (if c ∈ t then ⊥ else ball u) * Y := by split_ifs <;> simp
  rw [times, opImage_eq_mul (by sites), e]
  exact le_antisymm (sup_le (mul_le_sup (le_sup_left.trans v.le) y) le_sup_right) (sup_le (mul_le_sup (le_sup_left.trans v.ge) y) le_sup_right)

theorem times_le_cell (h : c ∈ t) : x.times t u Y ≤ x.cell A Z r c :=
  le_sup_of_le_right (by simpa [h] using x.times_sup m y r c)

theorem times_le_row : x.times t u Y ≤ x.row A Z r t := Finset.le_inf fun _ => x.times_le_cell m y

theorem times_le_deep : x.times t u Y ≤ x.row A (twist u Y) r t₁ := Finset.le_inf fun c _ =>
  (le_sup_left.trans (x.times_sup m y r c).le).trans (sup_le_sup_right (by split_ifs <;> simp) _)

theorem preimage_le (h : c ∉ t) :
    (sub (x.cone.eqn ∅ t u).graph).relPreimage (twist u Y ⊔ sub (x.cone.ker r c)) ≤ Y ⊔ sub (x.cone.ker r c) := by
  have v := x.times_sup m y r c
  have v' := congrArg (fun Y : K.Mod Unit => span Y) (x.times_sup m (lies_ball _ 0) r c)
  have keeps := (x.isFunction m).keeps r c
  simp only [h, ite_false, times] at v v'
  generalize x.cone.eqn ∅ t u = e at *
  generalize x.cone.ker r c = J at *
  have inj : e.graph.relPreimage J = J := by
    have l : J ≤ e.graph.relPreimage J := fun a m => by
      have : e.graph.Rel a fun _ => e (a ()) := Op.rel_graph.2 rfl
      exact mem_relPreimage.2 ⟨_, keeps (mem_relImage.2 ⟨a, m, this⟩), this⟩
    simp only [opImage, Hom.map_sup, Hom.map_relImage, span_sub, span_twist, span_ball, top_sup_eq, relImage_top] at v'
    have a := rk_relImage (R := e.graph) (X := e.graph.relPreimage J)
    have b := rk_relImage (R := e.graph) (X := ⊤)
    have := rk_mono (inf_le_right (a := e.graph.relPreimage J) (b := e.graph.comap .inl))
    have : rk (e.graph.relImage (e.graph.relPreimage J)) ≤ rk (J ⊓ e.graph.map .snd) :=
      rk_mono (le_inf (fun y m => by
        obtain ⟨_, m, h⟩ := mem_relImage.1 m
        obtain ⟨z, m, k⟩ := mem_relPreimage.1 m
        rwa [Laurent.unit_fun_eq.2 ((Op.rel_graph.1 h).symm.trans (Op.rel_graph.1 k))]) ((relImage_mono le_rfl le_top).trans_eq (relImage_top ..)))
    have := rk_sup_add_inf J (e.graph.map .snd)
    rw [sup_comm, v'] at this
    simp only [Op.graph_fst, inf_top_eq, top_inf_eq, relImage_top] at a b
    exact (eq_of_le_of_rk_le l (by linarith)).symm
  intro a m
  obtain ⟨_, m, e'⟩ := mem_relPreimage.1 m
  rw [← v, ← rel_sub_graph.1 e'] at m
  obtain ⟨_, i, j, hj, s⟩ := Lin.Sub.mem_sup.1 m
  obtain ⟨b, hb, rfl⟩ := mem_opImage.1 i
  refine Lin.Sub.mem_sup.2 ⟨b, hb, a - b, ?_, by simp⟩
  rw [← inj, Hom.map_relPreimage]
  exact mem_relPreimage.2 ⟨j, hj, rel_sub_graph.2 (by simp [← s])⟩

end

variable (a : ∀ z, On x.sitesᶜ (A z))
include a

theorem total_gap (y : Lies x.sitesᶜ Y) (z : Lies x.sitesᶜ Z) (v : Y ≲ Z) :
    x.total (gap A Y Z) r t = ∑ c ∈ t, x.γ.ε / x.μ * len Y (x.cell A Z r c) := by
  rw [total, mul_sum]; refine sum_congr rfl fun c _ => ?_
  have := x.pos
  rw [cell, len_sup_jets (x.cone.on_ker r c) y (by sites) (by within), gap, x.cone.exc_ker]; field_simp

theorem rowLen_le_add (h : Z ≤ Z') (z : Lies x.sitesᶜ Z) (z' : Lies x.sitesᶜ Z') (v : Y ≲ Z := by within) (v' : Z' ≲ Z := by within) :
    x.rowLen A Y Z r t ≤ x.rowLen A Y Z' r t + x.total (gap A Z' Z) r t := by
  rw [x.rowLen_split h subset_rfl, x.total_gap a z' z v']
  refine add_le_add_right ((x.rowLen_le_sum (by within)).trans (sum_le_sum fun c m => ?_)) _
  refine mul_le_mul_of_nonneg_left ((len_mono_left (inf_le_of_right_le ((inf_le m).trans ?_)) _
    ((v'.trans_le (x.le_cell ..)).sup .rfl)).trans_eq (len_sup ..)) x.unit_pos.le
  simp only [cell, ← sup_assoc, sup_eq_left.2 h, le_rfl]

theorem newton (i : t₀ ⊆ t) (m : x.γ.mass t₀ ≤ u) (l : Y' ≤ Y) (h : Z ≤ twist u Y') (y : Lies x.sitesᶜ Y') (z : Lies x.sitesᶜ Z)
    (v : Y ≲ Z := by within) : x.rowLen A Y (twist u Y') r t + x.total (gap A (twist u Y') Z) r t₀ +
      x.rowLen A (Y ⊓ x.row A (twist u Y') r t ⊓ x.row A Z r t₀) Z r t ≤ x.rowLen A Y Z r t := by
  rw [x.rowLen_split (Y := Y) h subset_rfl, x.rowLen_split (Y := Y ⊓ _) (le_refl Z) i, add_assoc, x.total_gap a (by sites) z (by within), ← mul_sum]
  gcongr _ + (?_ + _)
  refine mul_le_mul_of_nonneg_left (sum_le_len _ (fun c => by within [x.le_cell A Z r c]) fun c _ => ?_) x.unit_pos.le
  have m := (mass_mono (erase_subset c t₀)).trans m
  refine ⟨_, le_inf ((x.times_le m y).trans l) (x.times_le_deep m y), ?_, fun b h n => x.times_le_cell m y (mem_erase.2 ⟨n, h⟩)⟩
  have := x.times_sup m y r c
  rw [ite_eq_right (notMem_erase c t₀)] at this
  exact (le_sup_left.trans this.ge).trans (sup_le_sup_left le_sup_right _)

theorem shift (d : Disjoint t₀ t₁) (i : t₁ ⊆ t) (m : x.γ.mass t₀ ≤ u) (y : Lies x.sitesᶜ Y) (z : Lies x.sitesᶜ Z) (v : Y ≲ Z := by within) :
    x.rowLen A (twist u Y) Z r t₁ ≤ x.rowLen A (x.times t₀ u Y) Z r t := by
  obtain ⟨Z, rfl⟩ : ∃ Z', Z = twist u Z' := ⟨twist (-u) Z, by simp [twist_twist, twist_zero]⟩
  have z := lies_twist.1 z
  have l := x.times_le m y
  have o : twist u Z ≤ (sub (x.cone.eqn ∅ t₀ u).graph).relPreimage (x.row A (twist u Z) r t) := fun b h =>
    mem_relPreimage.2 ⟨_, x.le_row _ _ _ _ (opImage_le_iff.1 (x.times_le m (by sites)) b h), rel_sub_graph.2 rfl⟩
  rw [x.rowLen_twist u, rowLen, rowLen, times, len_opImage (l.trans_within (v.trans_le (x.le_row ..)))]
  refine mul_le_mul_of_nonneg_left (len_mono_right _ (Finset.le_inf fun c h => ?_) (v.trans_le o)) x.unit_pos.le
  refine le_trans (relPreimage_mono le_rfl ((inf_le (i h)).trans ?_)) (x.preimage_le m (by sites) (disjoint_right.1 d h))
  simp [cell]

theorem newton_shift (d : Disjoint t₀ t₁) (i₀ : t₀ ⊆ t) (i₁ : t₁ ⊆ t) (m : x.γ.mass t₀ ≤ u) (h : Z ≤ twist u Y) (y : Lies x.sitesᶜ Y)
    (z : Lies x.sitesᶜ Z) (v : Y ≲ Z := by within) :
    x.rowLen A Y (twist u Y) r t + x.total (gap A (twist u Y) Z) r t₀ + x.rowLen A (twist u Y) Z r t₁ ≤ x.rowLen A Y Z r t :=
  (add_le_add_right ((x.shift a d i₁ m y z).trans <| x.rowLen_mono
    (le_inf (le_inf (x.times_le m y) (x.times_le_deep m y)) (x.times_le_row m y)) le_rfl subset_rfl) _).trans (x.newton a i₀ m le_rfl h y z)

end Net
end RankTwoForms.Points.Balance
