import Gln.GaussianModel.SteinbergForms.Crossing.Vectors.RationalModels
import Gln.GaussianModel.SteinbergForms.Crossing.Averaging.ConjugateBasis

noncomputable section
namespace SteinbergForms.Lifting.Field
open GaussianFoundations GaussianFoundations.Galois Maass MeasureTheory Filter Descent Matrix
open RankTwoForms (ValuedField ValuedPow)
open RankTwoForms.ValuedField

variable {K K' N : Lin} [Tensor K] [ValuedField K] [Tensor K'] [ValuedField K'] [Tensor N] [Complete N] {n : ℕ} [NeZero n] {U U' V : Set Site} {X : Frames K n}
  {f : SitedFieldEmbedding N K} {W : ValuedPow (hyperfilter ℕ) 1 K}
set_option linter.unusedSectionVars false

section
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {F : S.Ground} {j : PartialFieldEmb F.const K} (π : Equiv.Perm Site)

theorem IsPlain.moved {A : Nets (Fin 2) n} {T : A.Parts} {d : (Fin 2 → ℕ) → ℕ} {R : Lifting.Rep K A.degrees (Fin <| d ·)} (h : IsPlain U T R) :
    IsPlain (π '' U) T (R.map (perm π).toHom) := by
  obtain ⟨δ, p, e⟩ := h.scalar
  have k (a) : (perm π).onMap (scalarMap δ : K.Map (Fin (d a)) _) = scalarMap δ := Lin.Map.graph_injective ((Hom.map_graph ..).symm.trans (On.fixed (S := ∅) (by simp) (by simp)))
  exact ⟨fun m => by simpa only [move_act, move_ball] using (move π).mono (h.integral m), fun m => by simpa using On.image (h.lies m) π, δ, p, fun a => by
    simp only [e, Hom.onMap_comp, k]⟩

namespace Frames

abbrev Other.moved (O : X.Other K') : (X.moved π).Other K' := letI Y := O.frames.moved π; ⟨O.Y, O.cut, Y.rep, Y.adic, Y.sites, Y.countable, O.nonempty.image _, Y.lies⟩

theorem box_of_plain {X : Bool → Frames K n} (h : ∀ c, IsPlain (X c).sites (X c).cut.parts (X c).rep) (d : Disjoint (X true).sites (X false).sites) : Nonempty (Box X) :=
  let ⟨ρ, b⟩ := exists_box (A := (X · |>.Y.nets)) (d := (X · |>.dim)) h d; ⟨ρ, b.adic h, fun m _ _ _ => by simp [b m]⟩

variable {π} {p : X.Path U j}

def Path.Joined.moved {O : X.Other K'} {u j'} (J : p.Joined O u j' U') (fix : ∀ s ∈ p.sites, π s = s) : (p.moved fix).Joined (O.moved π) u j' (π '' U') :=
  have e {α β : Type} [Finite α] [Finite β] (f : K.Map α β) : (perm π).onMap (u.onMap f) = u.onMap ((perm π).onMap f) :=
    Lin.Map.graph_injective (by simp only [← Hom.map_graph]; exact (u.map_perm ..).symm)
  { scales := J.scales, const := J.const, A := J.A, parts := J.parts
    countable := J.countable.image _
    subset := ⟨Set.image_mono J.subset.1, Set.image_mono J.subset.2⟩
    lies a := by simpa [Set.image_union, Set.image_congr (s := p.stop.sites) fun s z => fix s (.inl z)] using On.image (J.lies a) π
    off := p.off_moved fix J.off
    rep := J.rep.map (perm π).toHom
    plain := ⟨J.plain.1.moved π, by simpa only [Rep.map, e] using J.plain.2.moved π⟩
    plain_new := J.plain_new.moved π
    old := { J.old with act_eq m := (congrArg (perm π).onMap (J.old.act_eq m)).trans (e _) }
    new := { J.new with act_eq m := congrArg (perm π).onMap (J.new.act_eq m) }
    stable := by simpa only [u.map_perm] using (stable_moved π).2 J.stable
    ranks a := by simpa only [frame_moved, u.map_perm] using! p.ranks_moved fix (u.compPartialFieldEmb j) (J.ranks a) }

theorem IsRational.moved {C : ∀ {ι : Type} [Finite ι], K.Sub ι → Prop} {rel} (k : ∀ {ι : Type} [Finite ι] {A : K.Sub ι}, C A → C (perm π A)) :
    X.IsRational (.id K) C U rel → (X.moved π).IsRational (.id K) C (π '' U) (perm π <| rel ·) := by
  have e {α β : Type} [Finite α] [Finite β] (f : K.Map α β) : (SitedFieldEmbedding.id K).onMap f = f := Lin.Map.graph_injective (Hom.map_graph (SitedFieldEmbedding.id K).toHom).symm
  simp only [IsRational, e, List.forall_mem_cons]
  rintro ⟨g, h, int, inv, acts, rat⟩
  have i {α : Type} [Finite α] {f : K.Map α α} (h : f.act (ball 0) ≤ ball 0 ∧ On U f.graph) : ((perm π).onMap f).act (ball 0) ≤ ball 0 ∧ On (π '' U) ((perm π).onMap f).graph :=
    ⟨by simpa only [move_act, move_ball] using (move π).mono h.1, by simpa using On.image h.2 π⟩
  exact ⟨fun a => (perm π).onMap (g a), fun a => (perm π).onMap (h a), fun a => ⟨i (int a).1, i (int a).2.1, nofun⟩, fun a => by simp [← inv],
    fun a b s m => by simpa using k (acts a b s m), fun a => by simpa using k (rat a)⟩

theorem Path.HasModel.moved (h : p.HasModel f W) (fix : ∀ s ∈ p.sites, π s = s) : (p.moved fix).HasModel f W := ⟨h.plain.moved π, fun c d l => by
  obtain ⟨O, U', ⟨J⟩, d, r⟩ := h.out (c.preimage π.injective) (Set.disjoint_image_left.1 d) fun s m => by simpa [fix s m] using l m
  refine ⟨_, _, ⟨J.moved fix⟩, Set.disjoint_image_left.2 d, ?_⟩
  simp only [SitedFieldEmbedding.map_perm]
  exact r.moved (π := π) fun ⟨X, e⟩ => ⟨(perm π <| X ·), by simp [← e, f.map_perm, W.lim_perm]⟩⟩

theorem Path.One.unique [IsRich Ω] {I : Type} {𝒰 : Ultrafilter I} {L : Lin} {y : Cyc L F} {Y e a b x z} : p.One 𝒰 e a y Y x → p.One 𝒰 e b y Y z → x = z := by
  rintro ⟨P, U, u, h, -, -, rfl⟩ ⟨Q, V, v, k, -, -, rfl⟩
  congr! 4 with g
  refine Cyc.poly_ext F (max (max 1 (max a ‖y.frame.width‖)) (max 1 (max b ‖y.frame.width‖))) (u.union v) fun M m => ?_
  obtain ⟨_, _, ⟨_, -, a⟩, ⟨_, -, b⟩, e⟩ := h (Sections.alone M) g ⟨m.mem, (le_of_max_le_left <| m.le ·), m.off.mono_left le_sup_left⟩
  obtain ⟨_, _, ⟨_, -, c⟩, ⟨_, -, d⟩, k⟩ := k (Sections.alone M) g ⟨m.mem, (le_of_max_le_right <| m.le ·), m.off.mono_left le_sup_right⟩
  rw [tendsto_nhds_unique a c, tendsto_nhds_unique b d, ← k] at e
  simpa [Tuple.unit, M.unit_pos.ne', y.frame.unit_pos.ne'] using e

end Frames
end

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E : Lin} [Tensor E] [Complete E] [IsRich E] {𝔰 : Scope C E}
  {𝓜 : SteinbergForms.Model 𝔰} {e : 𝔾c → ℝ} (B : Basis 𝓜 e) {j : PartialFieldEmb 𝓜.v.const K}

def Frames.Path.HasCoords (p : X.Path U j) (σ : SitedFieldEmbedding B.K K) (V : Set Site) (z : Fin B.r → ℝ) : Prop := ∀ ⦃y v t⦄, Cyc.IsBundle B.base y v → ulim B.𝒰 t = y.rel →
  y.frame.sites ⊆ V → (∀ m, On V (t m)) → p.One B.𝒰 e (threshold 𝓜.S p.size p.path.length v) y (σ <| t ·) (Crossing.coords B y ⬝ᵥ z)

theorem _root_.SteinbergForms.Crossing.coords_basis (k) : Crossing.coords B (B.y k) = Pi.single k 1 :=
  (congrFun (mul_nonsing_inv B.matrix B.det_ne.isUnit) k).trans (funext fun _ => one_eq_pi_single)

variable {B} in
theorem Copies.paths [𝓜.S.Smooth] [IsRich N] {i : SitedFieldEmbedding B.K N} (Γ : Copies B i f) (q : ℚ →+* IntegralOperators K) (int : Integrable e) (symm : ∀ g, e g⁻¹ = e g) (eq : j = ground B (f.comp i))
    {X : Bool → Frames K n} {U : Bool → Set Site} {p : ∀ c, (X c).Path (U c) j} (has : ∀ c, (p c).HasModel f W) {v} (size : ∀ c, (p c).size = v) (count : V.Countable)
    (off : ∀ c, Disjoint (U c ∪ (p c).sites) V) (apart : Disjoint (U true ∪ (p true).sites) (U false ∪ (p false).sites)) (valid : ∀ a, (B.y a).Valid V) :
    ∃ z : Bool → Fin B.r → ℝ, (∀ c, (p c).HasCoords B (f.comp i) V (z c)) ∧
      ∀ R : Frames.Box X, R.Two B.𝒰 e (threshold₂ 𝓜.S v (p true).path.length (p false).path.length) (p true) (p false) (∑ a, ∑ b, z true a * B.matrix⁻¹ a b * z false b) := by
  subst eq
  obtain ⟨O, U', J, far, h⟩ : ∃ (O : ∀ c, (X c).Other W.K) (U' : Bool → _) (_ : ∀ c, (p c).Joined (O c) (W.diag one_pos) (ground B (((W.diag one_pos).comp f).comp i)) (U' c)),
      Disjoint (U' true ∪ (p true).sites) (U' false ∪ (p false).sites) ∧ ∀ c, Disjoint (U' c) V ∧
        (O c).frames.IsRational (.id _) (IsLimit f W) (U' c) (W.diag one_pos <| (p c).rel ·) := by
    have c : (V ∪ (p true).sites ∪ (p false).sites).Countable := (count.union (Cycle.countable_sitesOf _)).union (Cycle.countable_sitesOf _)
    have own c : Disjoint (U c) (p c).sites := (p c).isPath.disjoint
    simp only [Bool.forall_bool, Set.disjoint_union_left, Set.disjoint_union_right] at own off apart
    obtain ⟨O, U₁, ⟨J⟩, d, h⟩ := (has true).out (c.union (p false).countable) (by simp only [Set.disjoint_union_right]; tauto) fun _ m => .inl (.inl (.inr m))
    simp only [Set.disjoint_union_right] at d
    obtain ⟨O', U₀, ⟨J'⟩, d', h'⟩ := (has false).out (c.union J.countable) (((off.1.1.union_right apart.1.2.symm).union_right own.1).union_right d.2.symm) fun _ m => .inl (.inr m)
    simp only [Set.disjoint_union_right] at d'
    exact ⟨Bool.rec O' O, Bool.rec U₀ U₁, Bool.rec J' J, (d'.2.symm.union_right d.1.2).union_left (d'.1.1.2.symm.union_right apart.2.2), Bool.rec ⟨d'.1.1.1, h'⟩ ⟨d.1.1.1, h⟩⟩
  have agrees : Cyc.Agrees B.base (.uprod B.𝒰 fun _ => i) ((udiag B.𝒰 N).compPartialFieldEmb (ground B i)) := fun _ _ _ _ => SitedFieldEmbedding.uprod_ultralimit (fun _ => i) _
  choose y basis _ using fun a => exists_terms B i ((B.isBundle a).map agrees) ((valid a).map _)
  obtain ⟨z, one, two⟩ := Γ.kunneth W ((Transport.of (W.isScalingEmbedding₂ one_pos)).hom.comp q) int symm (X := (O · |>.frames)) (J · |>.path) (h · |>.2) count
    (fun c => (h c).1.union_left ((off c).mono_left le_sup_right)) far basis
  have max c : max (J true).path.size (J false).path.size = (p c).size := by simp [size]
  refine ⟨z, fun c x w t b lim sites on => ?_, fun R => ?_⟩
  · have : HasLim t := .of_on count on
    refine (J c).one ?_ (fun m => ⟨b.fits, sites, (f.comp i).on (on m)⟩) count (h c).1
    have := one c ⟨_, (i <| t ·), w, b.map agrees, (SitedFieldEmbedding.uprod_ultralimit (fun _ => i) t).symm.trans (congrArg _ lim), fun m => ⟨b.fits, sites, i.on (on m)⟩⟩
    have sym : B.matrix⁻¹ᵀ = B.matrix⁻¹ := by rw [transpose_nonsing_inv, show B.matrixᵀ = B.matrix from (Cyc.gram_comm symm ..).symm]
    simp only [basis, fun a => (b.mono (le_max_left w B.size)).pair_map (e := e) ((B.isBundle a).mono (le_max_right ..)) agrees] at this
    rw [← max c, Crossing.coords, ← sym, vecMul_transpose, dotProduct_comm]
    simp only [dotProduct, mulVec, Finset.mul_sum, ← mul_assoc]; exact this
  obtain ⟨R'⟩ := Frames.box_of_plain (X := (O · |>.frames)) (J · |>.plain_new) (far.mono ((J _).subset.2.trans le_sup_left) ((J _).subset.2.trans le_sup_left))
  exact Frames.Box.two_of_joined J (R' := R') R far ((max true).trans (size _) ▸ two R')

end SteinbergForms.Lifting.Field
