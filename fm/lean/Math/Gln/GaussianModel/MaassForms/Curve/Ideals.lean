import Gln.GaussianModel.MaassForms.Curve.Ideals.Jets
import Gln.GaussianModel.MaassForms.Curve.Ideals.Values

noncomputable section

namespace Maass.Curve

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Sheaf Filter Topology Function

variable {Ω : Lin} {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Finite κ] {E E' A B : Divisor G P} {ε : ℝ}

section

variable [Tensor Ω] [Complete Ω] [IsRich Ω] {C : Curve Ω G P} (v : C.Var) {T T' : Frame Ω G P}

theorem Var.h0_K_le (m : T ∈ v.frames) (ψ : Profile G) (w) :
    v.h0 (T.K (ψ.about v.pt)) w ≤ T.unit * (max (T.width - ψ.mass) 0 * max (w - ψ.mass) 0) := Ideals.h0_K_le v m ψ w
theorem Var.le_ht_K (m : T ∈ v.frames) (ψ : Profile G) : T.unit * (ψ.mass * (T.width - ψ.mass)) ≤ v.ht (T.K (ψ.about v.pt)) :=
  Ideals.le_ht_K v m ψ
theorem Var.h1_K_le (m : T ∈ v.frames) {ψ : Profile G} {w} (l : ψ.mass ≤ w) :
    v.h1 (T.K (ψ.about v.pt)) w ≤ T.unit * (ψ.mass ^ 2 + C.bound * ∫ g, ψ g ^ 2) := Ideals.h1_K_le v m l

theorem excess_box_le (m : T ∈ C.frames) (m' : T' ∈ C.frames) (d : Disjoint T.sites T'.sites) {ψ : Profile G} (p : 0 ≤ T.width) (a : A.mass ≤ T'.width)
    (h : ∀ x y, 0 < ψ.about x y → 0 < A x → ψ.about x y + A x ≤ E y) (f : ∀ u x, 0 < ψ u → 0 < A x → ψ.about x (u • x) = ψ u) :
    exc (T.box T' E A) (T.D T' ψ) ≤ T.unit * T'.unit * (ψ.mass * (T.width + T'.width - A.mass) + C.bound * ∫ g, ψ g ^ 2) :=
  Ideals.excess_box_le m m' d p a (fun u x p q => f u x p q ▸ h x _ (p.trans_eq (f u x p q).symm) q) fun x q => Ideals.injOn_of_about (f · x · q)

end

namespace Var.IsFunctionFieldOf

variable [World Ω] [IsRich Ω] {C : Curve Ω G P} {v : C.Var} (W : v.IsFunctionFieldOf) {T : Frame Ω G P} {X Y Y' : Ω.Sub ι}

theorem lenAt_sub_jets (m : T ∈ v.frames) (d : v.Div E) (b : Degrees.Bdl Y) (o : On T.sitesᶜ Y) (f : Mat ι κ) :
    lenAt (W.div E) f Y - T.jets E ((v.Γ T Y).map f) ⊥ ∈ Set.Icc 0 (v.h1 Y (T.width - E.mass)) := by
  rw [Frame.jets, Frame.mark, bot_inf_eq, sup_bot_eq]
  exact Set.Icc_subset_Icc_right (sub_le_self _ (Ideals.h1_nonneg W b _)) (Ideals.lenAt_sub_excess_mem_Icc W m d b o f)

theorem distAt_val (X : Ω.Sub ι) (p : 0 < ε) : ∀ᶠ α : Profile G in thin G, ∀ y, v.Rational y → distAt (W.div (α.about y)) X (v.val y X) ≤ ε :=
  Ideals.distAt_val W X p

theorem vol_tr (g : G) (E : ι → Divisor G P) (d : ∀ i, v.Div (E i)) (X : Ω.Sub ι) :
    vol (fun i => -W.div (E i)) (v.tr g X) = vol (fun i => -W.div (g • E i)) X := Ideals.vol_tr W g E d X
theorem lenAt_tr (g : G) (d : v.Div E) (f : Mat ι κ) (X : Ω.Sub ι) : lenAt (W.div E) f (v.tr g X) = lenAt (W.div (g • E)) f X :=
  Ideals.lenAt_tr W g d f X
theorem distAt_tr (g : G) (d : v.Div E) (X Y : Ω.Sub ι) : distAt (W.div E) (v.tr g X) (v.tr g Y) = distAt (W.div (g • E)) X Y :=
  Ideals.distAt_tr W g d X Y

include W in
theorem slopes_jets (M : ℝ) (p : 0 < ε) : ∀ᶠ α : Profile G in thin G, ∀ T ∈ v.frames, T.width ≤ M →
    GaussianFoundations.h0 (T.K (α.about v.pt)) (T.K 0) (-T.width) + GaussianFoundations.h1 (T.K (α.about v.pt)) (T.K 0) (-T.width) ≤ ε * T.unit * α.mass :=
  Ideals.slopes_jets W M p

include W in
theorem sections_quotient (m : T ∈ v.frames) (s : IsSubbundlePair Y' Y) (o' : On T.sitesᶜ Y') (o : On T.sitesᶜ Y) (d : v.Div E) (d' : v.Div E')
    (j : Disjoint E E') (e : E'.mass = E.mass) :
    |exc ((v.Γ T Y ⊓ (T.K E).pow ι ⊔ v.Γ T Y') ⊓ (v.Γ T Y ⊓ (T.K E').pow ι ⊔ v.Γ T Y')) (v.Γ T Y') / T.unit - GaussianFoundations.h0 Y' Y (T.width - 2 * E.mass)| ≤
      2 * v.h1 Y' (T.width - E.mass) := by
  have h := Ideals.sections_quotient W m s o' o d d' j e
  rw [abs_sub_comm, abs_of_nonneg h.1]; exact h.2

variable [Sheaves Ω]

theorem length_sub_excess_mem {Z : Ω.Sub κ} (m : T ∈ v.frames) (d : v.Div E) (b : Degrees.Bdl Y) (o : On T.sitesᶜ Y) (z : Degrees.Bdl Z) (o' : On T.sitesᶜ Z)
    (f : Mat ι κ) : len ((sheaf Y).map f) (sheaf Z ⊔ (ideal (W.div E)).pow κ) - exc ((v.Γ T Y).map f) (v.Γ T Z ⊔ (T.K E).pow κ) / T.unit ∈
      Set.Icc (-v.h1 Z (T.width - E.mass)) (v.h1 Y (T.width - E.mass)) := Ideals.length_sub_excess_mem_Icc W m d b o z o' f

theorem markedHeight_eq [Fintype κ] {E : κ → Divisor G P} {Z : κ → Ω.Sub ι} (d : ∀ k, v.Div (E k)) (j : Pairwise (Disjoint on E)) (c : ∀ k, v.const (Z k))
    (b : Degrees.Bdl Y) : v.htm (.range fun k => (E k, Z k)) Y = v.ht Y + ∑ k, len (sheaf Y) (sheaf (Z k) ⊔ (ideal (W.div (E k))).pow ι) :=
  Ideals.markedHeight_eq_add_sum_length W d j c b

theorem len_jets {s : Set (Divisor G P)} (u : Divisor.Uniform s) (M : ℝ) (p : 0 < ε) : ∀ᶠ α : Profile G in thin G, ∀ T ∈ v.frames, T.width ≤ M →
    ∀ E ∈ s, v.Div E → E.mass + α.mass ≤ T.width →
      let I := sheaf (T.K (α.about v.pt)) ⊔ sheaf (T.K E)
      let J := sheaf (T.K (α.about v.pt)) ⊔ sheaf (T.K 0) ⊓ ideal (W.div E)
      len I J + len J I ≤ ε * T.unit * α.mass := (Ideals.len_jets W u p).mono fun _ h T m _ => h T m

theorem K_vanishes (m : T ∈ v.frames) (d : v.Div E) (a : v.Div A) {γ : Profile G} (h : ∀ x y, 0 < γ.about x y → 0 < A x → γ.about x y + A x ≤ E y)
    (f : ∀ u x, 0 < γ u → 0 < A x → γ.about x (u • x) = γ u) :
    sheaf (T.K E) ≤ sheaf (T.K (γ.about v.pt)) ⊔ sheaf (T.K 0) ⊓ ideal (W.div A) :=
  (Ideals.K_vanishes W m d a (fun u x p q => f u x p q ▸ h x _ (p.trans_eq (f u x p q).symm) q) fun x q => Ideals.injOn_of_about (f · x · q)).le
    (Ideals.bdl_kernel_of_div W m v.div_zero) (T.K_le _) (T.K_le _)

theorem vanishes_of_isBox (m : T ∈ v.frames) (a : v.Div A) (b : v.Div B) {ψ : Profile G} (h : IsBox ψ A B) :
    sheaf (T.K (ψ.about v.pt)) ≤ sheaf (T.K A) ⊔ sheaf (T.K 0) ⊓ ideal (W.div B) :=
  (Ideals.vanishes_of_isBox W m a b h).le (Ideals.bdl_kernel_of_div W m v.div_zero) (T.K_le _) (T.K_le _)

end Var.IsFunctionFieldOf

end Maass.Curve
