import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.Degrees.Twist
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.Poles
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.Semicontinuous
import Gln.GaussianModel.RankTwo.BaseChange.Slopes.FrameExtension

noncomputable section
namespace SteinbergRankThree.Hodge.Variety
open GaussianFoundations GaussianFoundations.Galois Maass Descent.Heights Filter Topology
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {ξ : V.Cl} {ι κ : Type} [Finite ι] [Finite κ] {X Y : Ω.Sub Unit} {ε : ℝ}

theorem sheaves_perm (g) {X : Ω.Sub ι} (x : V.sheaves X) : V.sheaves (perm g X) := (Class.adjoin_le (P := pullClass (perm g).toHom V.sheaves)).2
  ⟨fun _ _ _ c => Class.le_adjoin _ _ (V.const.perm_mem g c), fun Y => sheaf_iff.1 (Sheaf.perm (by simpa using Sheaf.of_finite Y.2) g)⟩ x

private theorem covers_of_near {k : SubField Ω} (x : 0 < exc ⊤ X) (y : 0 < exc ⊤ Y) (h : dist X Y ≤ ε * exc ⊤ Y) :
    Sys.Covers k ε (sys ⊤ X) (sys ⊤ Y) := fun M m Λ l => le_of_mul_le_mul_left (by
  have a := div_le_div_of_nonneg_right (Sys.mul_le_add_inf k.top m.source l Y X) m.pos.le
  rw [add_div, ← Sys.excess_mul_hull_mul k.top m l, ← Sys.excess_mul_hull_mul k.top m l, ← mul_assoc, mul_div_cancel_right₀ _ m.pos.ne', top_inf_eq] at a
  have b := Sys.hull_le (Sys.source_mem_mul (X := sys ⊤ X) (Sys.source_mem_sys.2 k.top) m.source) l
  have := Sys.hull_nonneg (X := sys ⊤ X * M) (k := k) l; have := exc_nonneg Y X
  rw [dist_eq_excess_add_excess] at h
  linear_combination a + (sys ⊤ X * M).hull k Λ * excess_triangle₄ ⊤ Y X + exc Y X * b + Λ * h) y

theorem Semicontinuous.lower (s : Variety.Semicontinuous ξ) (n : Nef ξ) (y : V.Sheaf Y) (e : 0 < ε) :
    ∀ᶠ X in 𝓝 Y, V.Sheaf X → ξ ⬝ V.poles Y ≤ ξ ⬝ V.poles X + ε := by
  obtain z | p := (exc_nonneg ⊤ Y).eq_or_lt
  · exact .of_forall fun X _ => le_trans (by simp [poles, chern, ← z]) (add_nonneg (poles_nonneg n X) e.le)
  obtain ⟨η, q, lt⟩ := exists_pos_mul_lt e (exc ⊤ Y)
  obtain ⟨δ, d, h⟩ := s (y.finite_sys V.const.top p) q
  have near (f g : Ω.Sub Unit → ℝ) (l : f Y < g Y) (a : Continuous f := by fun_prop) (b : Continuous g := by fun_prop) :=
    a.continuousAt.eventually_lt b.continuousAt l
  filter_upwards [near (fun _ => 0) (exc ⊤ ·) p, near (dist · Y) (δ * exc ⊤ ·) (by simpa using mul_pos d p),
    near (dist · Y) (fun _ => δ * exc ⊤ Y) (by simpa using mul_pos d p),
    near (fun _ => exc ⊤ Y * (ξ ⬝ V.cls (sys ⊤ Y))) (exc ⊤ · * (ξ ⬝ V.cls (sys ⊤ Y) - η) + ε) (by linarith)] with X r a b c x
  simp only [poles, chern, Sys.rank_sys, dot_smul]
  linear_combination c.le + exc ⊤ X * h _ (x.finite_sys V.const.top r) (covers_of_near r p b.le) (covers_of_near p r (dist_comm X Y ▸ a.le))

variable (V) in
abbrev scalars : SubField V.field.lin := V.const.preimage V.field.incl

instance : RankTwoForms.Slopes.Plenty V.scalars := RankTwoForms.Slopes.plenty V.le V.packings V.swaps

omit [Complete Ω] in
theorem indep_incl {X : V.field.lin.Sub ι} {Y : V.field.lin.Sub κ} : Indep (V.field.incl X) (V.field.incl Y) ↔ Indep X Y :=
  exists_congr fun _ => V.field.incl.on_iff.and V.field.incl.on_iff

variable (s : Variety.Semicontinuous ξ) (n : Nef ξ) (dense : ∀ {ι : Type} [Finite ι] {Y : Ω.Sub ι}, V.field Y → Y ∈ closure {X | V.sheaves X})

def Semicontinuous.preheight : Preheight V.scalars where
  fin := pullClass V.field.incl.toHom V.sheaves
  c X := ξ ⬝ V.poles (V.field.incl X)
  cost := ⟨RankTwoForms.Slopes.Plenty.rich, fun _ _ _ c => n.cost_inter_poles_height_of_nef.le c, fun _ => poles_nonneg n _, n.cost_inter_poles_height_of_nef.const, fun x y => by simpa using n.cost_inter_poles_height_of_nef.submodular x y,
    fun x c i => by simpa using n.cost_inter_poles_height_of_nef.sup x c (indep_incl.2 i)⟩
  sup {X Y} x y i := by simpa using congr(ξ ⬝ $(poles_sup (sheaf_iff.2 x) (sheaf_iff.2 y) (indep_incl.2 i)))
  fin_perm g X x := (congrArg V.sheaves.Mem (V.field.incl.map_perm g X)).mpr (sheaves_perm g x)
  c_perm := by simp
  dense ι _ Y := Metric.mem_closure_iff.2 fun ε e => by
    obtain ⟨X, x, d⟩ := Metric.mem_closure_iff.1 (dense (V.field.incl_mem Y)) ε e
    obtain ⟨X, rfl⟩ := V.field.exists_incl (sheaves_le x)
    exact ⟨X, x, by simpa using d⟩
  lower y e := ((V.field.incl.continuous.tendsto _).eventually (s.lower n (sheaf_iff.2 y) e)).mono fun _ h x => h (sheaf_iff.2 x)

theorem Semicontinuous.hasPads (h : HasPads ξ) : (s.preheight n dense).HasPads := fun Z y Λ ε z p l e => by
  obtain ⟨A, S, c⟩ := h (Z := V.field.incl Z) (sheaf_iff.2 z) p l e
  obtain ⟨A, rfl⟩ := V.field.exists_incl c.sheaf.field
  obtain ⟨S, rfl⟩ := V.field.exists_incl (V.le c.const)
  refine ⟨A, S, sheaf_iff.1 c.sheaf, by simpa using c.rk_lt, indep_incl.1 c.indep, c.const, by simpa [preheight] using c.degree,
    fun Y G u v m a b i t g le => ?_, by simpa only [preheight, ← GaussianFoundations.Hom.map_sup, Emb.excess_hom_eq, Emb.rk_eq] using c.count⟩
  simpa only [preheight, ← GaussianFoundations.Hom.map_sup, Emb.excess_hom_eq, Emb.rk_eq] using
    c.raisesSlopes_quotient (G := V.field.incl G) (m := m) a b (V.field.incl_mem Y) (indep_incl.2 i) (fun X x => by
      obtain ⟨X, rfl⟩ := V.field.exists_incl x.field
      simpa [preheight] using t X (sheaf_iff.1 x)) (sheaf_iff.2 g) (by simpa)

end SteinbergRankThree.Hodge.Variety
