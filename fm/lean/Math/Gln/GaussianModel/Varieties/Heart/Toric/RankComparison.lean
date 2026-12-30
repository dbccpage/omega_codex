import Gln.GaussianModel.Varieties.Heart.Toric.Angles
import Gln.GaussianModel.Varieties.Heart.Toric.Value

noncomputable section
namespace GaussianVarieties.Heart
open CategoryTheory Limits RamanujanBound GaussianCohomology Submodule MulOpposite GaussianVarieties.Heart.Graded GaussianFoundations.Laurent
open RamanujanBound.Axes (space)
open scoped TensorProduct
variable {R ι κ : Type} [OpField R] [Algebra Qbar R] [Fintype ι] [Fintype κ] {r : ℕ} {a b : ℤ} {e : R →ₐ[Qbar] R}

def changeCoefficients (φ : R →ₐ[Qbar] R) (B : Type) [AddCommGroup B] [Module Qbar B] : R ⊗[Qbar] B →ₛₗ[(φ : R →+* R)] R ⊗[Qbar] B :=
  ⟨(φ.toLinearMap.rTensor B).toAddHom, fun c v => v.inductionOn (fun _ _ => congrArg (· ⊗ₜ _) (map_mul φ ..)) (by simp +contextual)⟩

@[simp] theorem changeCoefficients_tmul (φ : R →ₐ[Qbar] R) {B : Type} [AddCommGroup B] [Module Qbar B] (c) (v : B) : changeCoefficients φ B (c ⊗ₜ v) = φ c ⊗ₜ v := rfl

theorem changeCoefficients_mul (φ : R →ₐ[Qbar] R) {B : Type} [Ring B] [Algebra Qbar B] (v w) : changeCoefficients φ B (v * w) = changeCoefficients φ B v * changeCoefficients φ B w :=
  map_mul (Algebra.TensorProduct.map φ (.id Qbar B)) v w

theorem rise_baseChange (φ : R →ₐ[Qbar] R) {B : Type} [AddCommGroup B] [Module Qbar B] (P : Submodule Qbar B) : rise (changeCoefficients φ B) (P.baseChange R) = P.baseChange R := by
  rw [baseChange_eq_span]
  exact le_antisymm (gc_rise.l_le (span_le.2 fun _ ⟨v, m, e⟩ => subset_span ⟨v, m, by simp [← e]⟩)) (span_mono fun _ ⟨v, m, e⟩ => ⟨_, subset_span ⟨v, m, e⟩, by simp [← e]⟩)

theorem isInduced_changeCoefficients (φ : R →ₐ[Qbar] R) (B : Type) [AddCommGroup B] [Module Qbar B] : IsInduced (changeCoefficients φ B) := by
  obtain ⟨b, e⟩ : ∃ b : Module.Basis _ R _, ∀ i, changeCoefficients φ B (b i) = b i := ⟨(Module.Free.chooseBasis Qbar B).baseChange R, by simp⟩
  exact .of_universal (fun T _ _ f => ⟨b.constr ℕ (f ∘ b), LinearMap.congr_fun (b.ext (f₁ := (b.constr ℕ _).comp (changeCoefficients φ B)) (by simp [e]))⟩) fun _ _ h => b.ext fun i => e i ▸ h _

variable (r e b) in
structure Reg where
  {M : Graded R r}
  {W : Type}
  [group : AddCommGroup W]
  [module : Module R W]
  {x : Probe (toric R r).deg R W}
  {j : M.V →ₛₗ[(odd e : R →+* R)] W}
  lifts : Lifts (even e) M x j
  regular : M.Regular b

attribute [instance] Reg.group Reg.module

namespace Reg
variable {L M N : Reg r b e}

instance instCategory : Category (Reg r b e) where
  Hom M N := M.M ⟶ N.M
  id M := 𝟙 M.M
  comp f g := f ≫ g

instance instPreadditive : Preadditive (Reg r b e) where
  homGroup M N := inferInstanceAs (AddCommGroup (M.M ⟶ N.M))
  add_comp L M N := Preadditive.add_comp L.M M.M N.M
  comp_add L M N := Preadditive.comp_add L.M M.M N.M

abbrev hom (f : M ⟶ N) : M.M ⟶ N.M := f

abbrev of {M : Graded R r} (h : M.Regular b) : Reg r b e := ⟨(@exists_lifts _ _ _ _ _ _ _ _ _ M (commute_odd e) h.2 _ (isInduced_of _ _)).choose_spec, h⟩

instance : HasFiniteProducts (Reg r b e) := ⟨fun _ => ⟨fun F =>
  have : HasLimit (Discrete.functor (F.obj ∘ Discrete.mk)) := ⟨_, Fan.IsLimit.mk (Fan.mk (of (.pi fun i => (F.obj ⟨i⟩).regular)) (proj fun i => (F.obj ⟨i⟩).M))
    (fun s => homMk (.pi fun i => lin (hom (s.proj i))) (fun h _ _ => lin_mem _ h) fun j v => funext fun _ => lin_axis _ j v) (fun _ _ => rfl)
    fun _ _ e => Graded.hom_ext fun v => funext fun i => congr(lin (hom $(e i)) v)⟩
  hasLimit_of_iso Discrete.natIsoFunctor.symm⟩⟩

instance : HasFiniteBiproducts (Reg r b e) := .of_hasFiniteProducts

instance (priority := low) : Coherent (no_index M.M) := M.regular.coherent

variable (r e b) in
abbrev derived : Reg r b e ⥤ (space r).Mod R := ⟨(·.M.obj), (arrow <| hom ·), fun _ => arrow_id, fun _ _ => (arrow_comp ..).symm⟩

instance : (derived r b e).Additive := ⟨fun {_ _ f g} => arrow.map_add (hom f) (hom g)⟩

def up (f : M ⟶ N) : M.W →ₗ[R] N.W := M.lifts.induced.map N.j (lin (hom f))

theorem up_apply (f : M ⟶ N) (v) : up f (M.j v) = N.j (lin (hom f) v) := IsInduced.map_apply ..

theorem up_eq (f : M ⟶ N) {g : M.W →ₗ[R] N.W} (h : ∀ v, g (M.j v) = N.j (lin (hom f) v)) : up f = g := M.lifts.induced.hom_ext (by simp [up_apply, h])

theorem up_comp (f : L ⟶ M) (g : M ⟶ N) : up (f ≫ g) = up g ∘ₗ up f := up_eq _ fun v => by simp [up_apply]; rfl

theorem up_mat (f : M ⟶ N) (m : Matrix ι κ _) (v) : (up f).compLeft κ (M.x.mat m v) = N.x.mat m ((up f).compLeft ι v) :=
  M.x.mat_comm (fun _ _ => M.lifts.comm N.lifts (lin_axis _) (up_apply f) _) v

theorem up_mem (f : M ⟶ N) {v} (h : v ∈ M.x.deg a) : up f v ∈ N.x.deg a := (N.lifts.deg a).ge (rise_mem (up_apply f) (fun _ => lin_mem _) ((M.lifts.deg a).le h))

theorem up_ker (f : M ⟶ N) (m : Matrix ι κ _) {v} (h : v ∈ M.x.ker m a) : (up f).compLeft ι v ∈ N.x.ker m a :=
  ⟨fun i t => up_mem f (h.1 i t), (up_mat ..).symm.trans ((congrArg _ h.2).trans (map_zero _))⟩

theorem ker_up (f : M ⟶ N) (a) : M.x.deg a ⊓ (up f).ker = rise M.j ((Graded.ker (hom f)).P.deg a) := by
  rw [M.lifts.deg, ← rise_ker M.lifts.induced N.lifts.induced (up_apply f), ← rise_inf M.lifts.induced]; rfl

end Reg

variable (R) in
@[simps] def flipRows (V ι κ : Type) [AddCommGroup V] [Module R V] : (ι → κ → V) ≃ₗ[R] κ → ι → V := ⟨⟨⟨fun v k i => v i k, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun v i k => v k i, fun _ => rfl, fun _ => rfl⟩

theorem map_rows {V W : Type} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] (f : V →ₗ[R] W) (A) : (rows ι A).map (f.compLeft ι) = rows ι (A.map f) :=
  le_antisymm (map_le_iff_le_comap.2 fun _ h i t => mem_map_of_mem (h i t)) fun _ h => by choose v m e using fun i => h i trivial; exact ⟨v, fun i _ => m i, funext e⟩

namespace Bundle
open Reg
variable (K : Bundle R r) {L M N : Reg r b e}

variable (e b) in
abbrev value : Reg r b e ⥤ ModuleCat.{0} R where
  obj M := .of R (M.x.ker (K.cx.d 0) (K.tw 1))
  map f := ModuleCat.ofHom (((up f).compLeft _).restrict fun _ => up_ker f _)
  map_id M := by ext; exact congr($(up_eq (𝟙 M) (g := .id) fun _ => rfl) _)
  map_comp f g := by ext; exact congr($(up_comp f g) _)

instance : (K.value b e).Additive := ⟨fun {_ _ f g} => by ext; exact congr($(up_eq (f + g) (g := up f + up g) fun _ => by simp [up_apply, ← map_add]; rfl) _)⟩

theorem range_value (f : M ⟶ N) : ((K.value b e).map f).hom.range.map (Submodule.subtype _) = (M.x.ker (K.cx.d 0) (K.tw 1)).map ((up f).compLeft _) := by
  conv_rhs => rw [← range_subtype (M.x.ker ..)]
  simp only [← LinearMap.range_comp]; rfl

theorem rank_value (f : M ⟶ N) : linearMapRealRank ((K.value b e).map f).hom = rdim R ((M.x.ker (K.cx.d 0) (K.tw 1)).map ((up f).compLeft _)) := by
  rw [← range_value, Marked.realDim_map_eq₂ (by simp)]; rfl

variable {K} (le : ∀ p, b < K.tw p)
include le

theorem ker_eq (M : Reg r b e) (p) : M.x.ker (K.cx.d p) (K.tw (p + 1)) = (rows _ (M.x.deg (K.tw (p + 2)))).map (M.x.mat (K.cx.d (p + 1))) := by
  simpa only [add_zero] using M.lifts.ker_eq (a := 0) M.regular K (by simpa) p

theorem map_ker (f : M ⟶ N) : (M.x.ker (K.cx.d 0) (K.tw 1)).map ((up f).compLeft _) = (rows _ ((M.x.deg (K.tw 2)).map (up f))).map (N.x.mat (K.cx.d 1)) := by
  rw [ker_eq le M 0, ← map_rows, ← map_comp, ← map_comp]
  exact congrArg (Submodule.map · _) (LinearMap.ext (up_mat f _))

variable (K) in
def corank (f : M ⟶ N) : ℝ := Marked.exc (rows _ ((M.x.deg (K.tw 2)).map (up f))) ((rows _ (N.x.deg (K.tw 3))).map (N.x.mat (K.cx.d 2)))

theorem rank_eq (f : M ⟶ N) : linearMapRealRank ((K.value b e).map f).hom = K.corank f := by
  rw [rank_value, map_ker le, ← Marked.exc_ker_eq_rdim_map, corank, ← ker_eq le N 1, Marked.exc, Marked.exc, ← inf_assoc,
    inf_of_le_left (b := rows _ (N.x.deg _)) (pi_mono fun _ _ => map_le_iff_le_comap.2 fun _ => up_mem f)]

omit le in
theorem map_up (f : M ⟶ N) (a) : (M.x.deg a).map (up f) = rise N.j ((M.M.P.deg a).map (lin (hom f))) := by rw [M.lifts.deg, map_rise (up_apply f)]

omit le in
theorem corank_add {A B : Reg r b e} (f : M ⟶ N) (p : L ⟶ N) (u : A ⟶ L) (v : B ⟶ L) (onto : (L.M.P.deg (K.tw 3)).map (lin (hom p)) = N.M.P.deg (K.tw 3))
    (ker : (A.M.P.deg (K.tw 2)).map (lin (hom u)) = (Graded.ker (hom p)).P.deg (K.tw 2)) (i) (fac : i ≫ v = u)
    (same : (B.M.P.deg (K.tw 2)).map (lin (hom (v ≫ p))) = (M.M.P.deg (K.tw 2)).map (lin (hom f))) : K.corank v = K.corank u + K.corank f := by
  have sub : (A.x.deg (K.tw 2)).map (up u) ≤ (B.x.deg (K.tw 2)).map (up v) := map_le_iff_le_comap.2 fun _ m => ⟨_, up_mem i m, by rw [← fac, up_comp]; rfl⟩
  rw [corank, exc_eq_exc_add_exc_sup (pi_mono fun _ _ => sub)]
  refine congrArg _ ?_
  rw [corank, map_up f, ← same, ← map_up, up_comp, map_comp, ← map_rows (up p), Marked.excess_map_eq_excess_comap, N.lifts.deg, ← onto, ← map_up, ← map_rows (up p), ← map_comp,
    ← show (up p).compLeft _ ∘ₗ L.x.mat _ = N.x.mat _ ∘ₗ (up p).compLeft _ from LinearMap.ext (up_mat p (K.cx.d 2)), map_comp, comap_map_eq, map_up u, ker, ← ker_up]
  refine congrArg (fun A : Submodule R _ => _ - rdim R A) (le_antisymm (inf_le_inf_left _ (sup_le_sup_left (fun _ m => funext fun i => (m i trivial).2) _)) fun _ ⟨m, n⟩ => ⟨m, ?_⟩)
  obtain ⟨_, ⟨y, k, rfl⟩, z, e, rfl⟩ := mem_sup.1 n
  refine add_mem_sup (mem_map_of_mem k) fun i t => ⟨(Submodule.add_mem_iff_right _ (L.x.mat_mem (K.cx.maps 2) k i t)).1 ?_, congrFun e i⟩
  exact (map_le_iff_le_comap.2 fun _ => up_mem v) (m i t)

variable (r) in
abbrev _root_.GaussianVarieties.Heart.Reg.free (L : Reg r 0 e) (ι : Type) [Fintype ι] (a) (l : 0 ≤ b + a := by omega) : Reg r b e := ⟨L.lifts.pi ι a, .pi fun _ => L.regular.twist a l⟩

omit le in
variable (r e) in
abbrev _root_.GaussianVarieties.Heart.Reg.line : Reg r 0 e := ⟨(exists_lifts (M := Heart.line R r) (commute_odd e) (isInduced_changeCoefficients ..)).choose_spec, regular_line⟩

omit le in
theorem _root_.GaussianVarieties.Heart.exists_both {M : Graded R r} (f : Heart.free R r ι a ⟶ M) (g : Heart.free R r κ a ⟶ M) :
    ∃ (v : Heart.free R r (ι ⊕ κ) a ⟶ M) (i j p q : _), i ≫ v = f ∧ j ≫ v = g ∧ v = p ≫ f + q ≫ g := by
  let pr {μ : Type} (c : μ → ι ⊕ κ) : Heart.free R r _ a ⟶ Heart.free R r μ a := homMk (.funLeft R _ c) (fun h i t => h _ t) fun _ _ => rfl
  let lift {L} (u : ι ⊕ κ → (L ⟶ _)) : L ⟶ Heart.free R r _ a := homMk (.pi (Graded.lin <| u ·)) (fun h i _ => lin_mem (u i) h) fun j v => funext fun i => lin_axis (u i) j v
  exact ⟨pr .inl ≫ f + pr .inr ≫ g, lift (Sum.elim (proj _) 0), lift (Sum.elim 0 (proj _)), pr .inl, pr .inr, Graded.hom_ext fun v => (add_eq_left (a := Graded.lin f v)).2 (map_zero (Graded.lin g)),
    Graded.hom_ext fun v => (add_eq_right (b := Graded.lin g v)).2 (map_zero (Graded.lin f)), rfl⟩

omit le in
theorem _root_.GaussianVarieties.Heart.exists_lift {M N : Graded R r} (f : Heart.free R r ι (-a) ⟶ N) {p : M ⟶ N} (h : N.P.deg a ≤ (M.P.deg a).map (Graded.lin p)) : ∃ g, g ≫ p = f := by
  classical
  choose y mem val using fun i => h (lin_mem f (single_mem i))
  exact ⟨fromFree y (by rwa [neg_neg]), free_ext fun i => (congrArg (Graded.lin p) (fromFree_single ..)).trans (val i)⟩

set_option maxHeartbeats 600000 in
omit le in
theorem sameRanks (le : ∀ p, b + 1 < K.tw p) {F : FormsAsCovers.Hall.Angles.RankFn _} (vanish : ∀ (M : Graded R r) [Coherent M], M.Regular (b + 2) → F.dim (M.obj⟦(1 : ℤ)⟧) = 0)
    (base : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (f : (Reg.line r e).free (b := b + 1) r ι (-(b + 1)) ⟶ (Reg.line r e).free r κ (-b)), F.r (arrow (hom f)) = K.corank f) :
    SameRanks (derived r b e) (K.value b e) F := by
  refine ⟨fun _ => inferInstance, fun {M N} f => ?_⟩
  have onto {M N : Graded R r} [Coherent M] [Coherent N] {p : M ⟶ N} {a} (s : Short a (fromKer p) p) (h : (Graded.ker p).Regular (a + 1)) (l : a ≤ b + 1) :
      F.r (arrow p) = F.dim N.obj := have := h.coherent; F.onto' s.arrow (vanish _ (h.mono (by omega)))
  have full {M N : Graded R r} {p : M ⟶ N} {a} (s : Short a (fromKer p) p) (l : a ≤ b + 1) (q) : (M.P.deg (K.tw q)).map (lin p) = N.P.deg (K.tw q) :=
    (map_le_iff_le_comap.2 fun _ => lin_mem p).antisymm (s.onto _ (l.trans (le q).le))
  obtain ⟨k, p, s, z⟩ := N.regular.exists_cover
  obtain ⟨m, u, s', z'⟩ := z.exists_cover
  obtain ⟨n, q, t, w⟩ := (M.regular.mono (b := b + 1) (by omega)).exists_cover
  have := z.coherent
  obtain ⟨g, val⟩ := Heart.exists_lift (q ≫ hom f) (s.onto _ (by omega))
  obtain ⟨v, inl, inr, fst, snd, left, right, both⟩ := exists_both (u ≫ fromKer p) g
  replace both : v ≫ p = snd ≫ q ≫ hom f := by
    rw [both, Preadditive.add_comp, Category.assoc, show (u ≫ fromKer p) ≫ p = 0 from free_ext fun i => (lin_mem u (single_mem (b := b + 1) i)).2, Category.assoc, val, comp_zero, zero_add]
  have back : inr ≫ v ≫ p = q ≫ hom f := by rw [← Category.assoc, right, val]
  let M' : Reg r (b + 1) e := ⟨M.lifts, M.regular.mono (by omega)⟩
  let N' : Reg r (b + 1) e := ⟨N.lifts, N.regular.mono (by omega)⟩
  have same : ((free R r _ (-(b + 1))).P.deg (K.tw 2)).map (lin (v ≫ p)) = (M.M.P.deg (K.tw 2)).map (lin (hom f)) := by
    rw [← full t le_rfl 2, ← map_comp]
    refine le_antisymm ?_ ?_ <;> rintro _ ⟨x, m, rfl⟩
    exacts [⟨_, lin_mem snd m, congr(lin $both x).symm⟩, ⟨_, lin_mem inr m, congr(lin $back x)⟩]
  have add := K.corank_add (M := M') (N := N') (L := (Reg.line r e).free r (Fin k) (-b)) (A := (Reg.line r e).free r (Fin m) (-(b + 1)))
    (B := (Reg.line r e).free r (Fin m ⊕ Fin n) (-(b + 1))) f p (CategoryStruct.comp (obj := Graded R r) u (fromKer p)) v (full s (by omega) 3)
    (full s' le_rfl 2) inl left same
  rw [← base, ← base, ← rank_eq le] at add
  refine add_left_cancel (.trans ?_ add)
  have ex : F.IsExact (arrow u ≫ arrow (fromKer p)) (arrow p) := ⟨by simp [s.arrow.zero], by rw [F.onto_comp (onto s' z' le_rfl), F.exact s.arrow]⟩
  rw [arrow_comp] at ex
  rw [FormsAsCovers.Hall.Angles.Free.r_desc ex.zero ex.add (arrow inl) (k := arrow v) (by rw [arrow_comp, left])]
  refine congrArg _ ((F.onto_comp (onto t w le_rfl) _).symm.trans ?_)
  exact (F.le_of_eq_comp (arrow inr) (𝟙 _) (by simp only [Category.comp_id, arrow_comp, back])).antisymm
    (F.le_of_eq_comp (arrow snd) (𝟙 _) (by simp only [Category.comp_id, arrow_comp, both]))

end Bundle
end GaussianVarieties.Heart
