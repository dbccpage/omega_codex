import Gln.GaussianModel.Varieties.CycleClasses.Smoothing
import Gln.GaussianModel.Varieties.MarkedSpace.Basic

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
namespace GaussianVarieties.Product
open GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety GaussianVarieties.Class Function CategoryTheory Marked Submodule
open Fintype (card)

variable {R σ τ : Type} {I : Type*} [OpField R] [Algebra Qbar R] [Fintype σ] [LinearOrder σ] [Fintype τ] [LinearOrder τ] {X : Variety Qbar} {A B C : X.Rep R}
  [Spaced A] [Spaced B] [Spaced C] (z : σ → X.Form) (g : X.G)

variable (R) in
def halved : Pairing Qbar R R R := ⟨⟨evens, fun _ => copyAlong_algebraMap _⟩, ⟨odds, fun _ => copyAlong_algebraMap _⟩, fun _ _ => (commute_halves ..).symm⟩

theorem box_halved {X Y : Variety Qbar} [X.Projective] [Y.Projective] (x : ClassSpace X R) (y : ClassSpace Y R) : ClassSpace.box (halved R) x y = ClassSpace.box (.sites Qbar R) x y :=
  ClassSpace.box_copies (e := .trans .inr Angles.Exact.halves.toEmbedding) (e' := .trans .inl Angles.Exact.halves.toEmbedding) (by simp [Set.disjoint_left]) x y

variable (A) in
def upper (k : ℕ) : ℝ := exc (chains A z g ⊓ (diff A z).ker ⊓ .pi {T | T.card < k} fun _ => ⊥) ((chains A z g).map (diff A z))

instance : FinDim R (chains A z g) := ⟨finite_chains A z g⟩

theorem upper_zero : upper A z g 0 = defect A z g := by
  rw [upper, show Submodule.pi _ _ = ⊤ by simp, inf_top_eq, excess_of_ge₃ (by rintro _ ⟨c, m, rfl⟩; exact ⟨diff_mem _ _ c m, diff_diff ..⟩), (defect_eq ..).2]
  linarith [realModuleDim_inf_ker_add_map (diff A z) (chains A z g)]

theorem upper_top : upper A z g (card σ + 1) = 0 :=
  excess_eq_zero_of_le₂ fun c m => (show 0 = c from funext fun T => (m.2 T (Nat.lt_succ_of_le T.card_le_univ)).symm) ▸ zero_mem _

theorem upper_le (u : A ⟶ B) (v : B ⟶ C) (e : Exact u.hom v.hom) (s : Surjective v.hom) (k) :
    upper C z g k ≤ (∑ T : Finset σ, Class.dim (Rep.ker u) (g + ∑ j ∈ T, (z j).deg) + upper A z g (k + 1)) + defect B z g := by
  let U := u.lin.compLeft (Finset σ)
  let V := v.lin.compLeft (Finset σ)
  have du (c) : U (diff A z c) = diff B z (U c) := Jets.kos_comp (fun _ _ => u.hom.map_smul ..) c
  have dv (c) : V (diff B z c) = diff C z (V c) := Jets.kos_comp (fun _ _ => v.hom.map_smul ..) c
  let Y := chains A z g ⊓ (U ∘ₗ diff A z).ker ⊓ .pi {T | T.card < k + 1} fun _ => ⊥
  let P (Y : Submodule R _) := chains B z g ⊓ (Y.map U).comap (diff B z)
  refine (excess_triangle₅ ((P ((chains A z g).map (diff A z))).map V)).trans (add_le_add ?_ ?_)
  · calc _ ≤ exc ((P Y).map V) ((P ((chains A z g).map (diff A z))).map V) := excess_mono₄ (fun c m => ?_) le_rfl
      _ ≤ exc (P Y) (P _) := excess_map_le₄
      _ ≤ exc Y ((chains A z g).map (diff A z)) := excess_inf_le₃.trans <| by
        rw [excess_eq_zero_of_le₂ inf_le_left, zero_add, ← excess_map_eq_excess_comap]; exact (excess_mono₄ (map_le_iff_le_comap.2 inf_le_right) le_rfl).trans excess_map_le₄
      _ ≤ _ := (excess_mono₄ le_rfl (inf_le_right (a := (diff A z).ker))).trans (excess_inf₃.trans_le (add_le_add ?_ (excess_mono₄ (A' := Y ⊓ (diff A z).ker) (by exact fun c m => ⟨⟨m.1.1.1, m.2⟩, m.1.2⟩) le_rfl)))
    · obtain ⟨b, l, rfl⟩ := (map_chains z v g c).2 ⟨m.1.1, fun _ => s _⟩
      let b' (T : Finset σ) := if T.card < k then 0 else b T
      have l' : b' ∈ chains B z g := fun T t => by dsimp only [b']; split_ifs; exacts [zero_mem _, l T t]
      have q : V b' = V b := funext fun T => show v (ite ..) = _ by split_ifs with h; exacts [(map_zero _).trans (m.2 T h).symm, rfl]
      obtain ⟨a, n, h⟩ := (map_chains z u g _).2 ⟨diff_mem _ _ b' l', fun T => (e _).1 (congrFun (show V (diff B z b') = 0 by rw [dv, q]; exact m.1.2) T)⟩
      let a' (T : Finset σ) := if T.card < k + 1 then 0 else a T
      replace h : U a' = diff B z b' := funext fun T => show u (ite ..) = _ by
        split_ifs with t
        exacts [(map_zero _).trans ((Jets.kos_apply ..).trans (Finset.sum_eq_zero fun j m => by simp [b', (Finset.card_erase_lt_of_mem m).trans_le (Nat.le_of_lt_succ t)])).symm, congrFun h T]
      exact ⟨b', ⟨l', a', ⟨⟨fun T t => by dsimp only [a']; split_ifs; exacts [zero_mem _, n T t], (du a').trans (h ▸ diff_diff ..)⟩, fun _ t => ite_eq_left t⟩, h⟩, q⟩
    rw [exc_ker_eq_rdim_map]
    let _ := Variety.Rep.instModuleCarrier (Rep.ker u)
    refine (realModuleDim_mono (A := Y.map (diff A z)) (B := (chains (Rep.ker u) z g).map ((Rep.fromKer u).lin.compLeft _)) (map_le_iff_le_comap.2 fun a m =>
      (map_chains ..).2 ⟨diff_mem _ _ a m.1.1, fun T => ⟨⟨_, congrFun m.1.2 T⟩, rfl⟩⟩)).trans (Marked.realDim_map_le₂.trans ?_)
    have := fun d => Module.Finite.equiv (levelPart (Rep.ker u) d).symm
    exact (GaussianVarieties.rdim_pi_univ_eq_sum _).trans_le (Finset.sum_le_sum fun T _ => (realModuleDim_congr (levelPart ..)).le)
  rw [← upper_zero]
  refine (excess_mono₄ (map_le_iff_le_comap.2 ?_) (map_le_iff_le_comap.2 ?_)).trans (excess_map_le₄ (g := V))
  · rintro b ⟨m, _, ⟨a, l, rfl⟩, h⟩
    exact ⟨b - U a, ⟨⟨sub_mem m fun T t => u.mod.map_mem (l T t), (map_sub ..).trans (by rw [← du, h, sub_self])⟩, nofun⟩, (map_sub ..).trans (sub_eq_self.2 (funext fun _ => e.apply_apply_eq_zero _))⟩
  · rintro _ ⟨b, m, rfl⟩; exact ⟨V b, fun T t => v.mod.map_mem (m T t), (dv b).symm⟩

theorem defect_syzygy₂ {o : Order I} {x : I → X.System τ} {tw} (L : ∀ i, Jets.Cx (x i).scale tw) (G : Family X R I) (z : I → σ → X.Form) (d : I → X.G)
    (a : ∀ p ≤ card σ + 1, o fun i => defect (term (G i) (L i) p) (z i) (d i))
    (b : ∀ p ≤ card σ + 1, ∀ T, o fun i => Class.dim (Rep.ker (toTerm (G i) (L i) p)) (d i + ∑ j ∈ T, (z i j).deg)) : o fun i => defect (syz (G i) (L i) 1) (z i) (d i) := by
  simp only [← upper_zero]
  exact Nat.decreasingInduction (motive := fun k _ => o fun i => upper (syz (G i) (L i) (k + 1)) (z i) (d i) k)
    (fun k l h => o.le (o.add (o.add (o.sum .univ fun T _ => b _ l T) h) (a _ l)) fun i => upper_le _ _ (toTerm (G i) (L i) (k + 1)) (Rep.toCoker (step ..))
      (fun _ => (Submodule.Quotient.mk_eq_zero _).trans ⟨fun ⟨m, h⟩ => ⟨mkQ _ m, h⟩, by rintro ⟨⟨m⟩, h⟩; exact ⟨m, h⟩⟩) (mkQ_surjective _) k) (o.le o.zero fun _ => (upper_top ..).le) (card σ + 1).zero_le

variable {x : X.System τ} {tw : ℕ → ℤ} (L : Jets.Cx x.scale tw) {Y : Variety Qbar} (f : Map X Y) [f.Linear]

abbrev convolve : X.Rep R ⥤ Y.Rep R where
  obj G := (syz G L 1).push f
  map u := Rep.pushMap (syzygyMap L u 1) f
  map_id G := Rep.mod_injective ((congrArg f.pushFunctor.map (Mod.hom_injective (LinearMap.ext (by rintro ⟨m⟩; rfl)))).trans (f.pushFunctor.map_id _))
  map_comp u v := Rep.mod_injective ((congrArg f.pushFunctor.map (Mod.hom_injective (LinearMap.ext (by rintro ⟨m⟩; rfl)))).trans (f.pushFunctor.map_comp ..))

instance : (convolve (R := R) L f).Additive :=
  ⟨Rep.mod_injective ((congrArg f.pushFunctor.map (Mod.hom_injective (LinearMap.ext (by rintro ⟨m⟩; rfl)))).trans f.pushFunctor.map_add)⟩

omit [Fintype τ] [LinearOrder τ] in
theorem seq_convolve (s : Seq A B C) : ∃ (u : (convolve L f).obj A ⟶ (convolve L f).obj B) (v : _ ⟶ (convolve L f).obj C), (Exact u.hom v.hom ∧ Surjective v.hom) ∧
    ∀ d, Class.dim (Rep.ker u) d ≤ Class.dim (Rep.ker (toTerm A L 0)) (f.deg d) := by
  obtain ⟨u, v, i, e, s⟩ := s
  have h := syzygyMap_exact L e s 1
  refine ⟨(convolve L f).map u, (convolve L f).map v, ⟨f.pushMap_exact h.1, f.pushMap_surjective h.2⟩, fun d => ?_⟩
  rw [dim_ker, dim_ker, dim_push, lrank_pushMap, sub_le_sub_iff_left]
  refine ((realModuleDim_congr (equivMapOfInjective _ (Rep.part_injective (u := termMap L u 0) i.comp_left _) _)).trans (linearMapRealRank_comp ..).symm).trans_le ?_
  rw [show _ ∘ₗ _ = (toTerm B L 0).part _ ∘ₗ (syzygyMap L u 1).part (f.deg d) from LinearMap.ext fun ⟨m, _⟩ => Rep.Part.ext (by obtain ⟨m⟩ := m; exact (step_termMap L u m).symm), linearMapRealRank_comp]
  exact Marked.realDim_map_le₂

omit [Fintype τ] [LinearOrder τ] in
variable {L} in
theorem good_convolve [X.Projective] [X.IsSmooth] {S} [e : Embedded Y S] (sh : A.IsSheaf) {c} (split : ∀ n, L.Split c n) {V v} (pres : L.tail.Presents V v) (b : X.Bundle V)
    {u g} (pos : ∀ i, 0 < u i) (good : ∀ n : ℕ, ∀ p ≤ 2 + X.width, A.Good (f.deg (g + n • e.unit u) + tw p • x.deg)) :
    ((convolve L f).obj A).Good g ∧ ((convolve L f).obj A).cl = ClassSpace.push f (ClassSpace.ord R V * A.cl) := by
  have pol := e.polarises pos
  have G (n) := good_syzygy (p := 1) split sh (good n)
  have r : (syz A L 1).RegularFrom (f.deg (e.unit u)) (f.deg g) := fun n => (Rep.Fine.of_good (G n) inferInstance inferInstance).cast (by rw [map_add, map_nsmul])
  have H (n) := bijective_pushMap (syz A L 1).toH f (Rep.bijective_toCohomology_part (G n))
  refine ⟨(good_of_ray _ pol.ample H).2 (r.push _ pol (generated_unit Y _)).1.good, (Rep.like_of_ray _ pol.ample H).cl.trans ?_⟩
  rw [← ClassSpace.push_cl _ (isSheaf_syzygy split sh 1) pol r, ← ClassSpace.times_eq_mul b, ClassSpace.times_cl b sh]
  exact congrArg _ (syzygy_zero_like_tensor A pres).cl

end GaussianVarieties.Product
