import Gln.GaussianModel.Foundations.Integers.CoverAsCurve
import Gln.GaussianModel.Foundations.Fibres.Defs
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields

noncomputable section
namespace GaussianFoundations.Integers.Realisation
open Lin.Sub Filter Topology Galois
open Maass (HasLim ulim FieldUltrapower udiag ultralimit_congr₄)
variable {L L' : Lin} [World L] [HasCopies L] [World L'] [Sheaves L'] [Places L'] {Θ : Theta L} {Z : Flow} {N : Cover Θ Z} (R : Realisation N L')

theorem eventually_forall_tr {ι : Type} [Finite ι] {Y : L'.Sub ι} (a : R.curve.Alg Y) :
    ∀ᶠ c : Copy L' L in R.ext.copies, N.field (c Y) ∧ ∀ u, c.dom (R.curve.tr u Y) ∧ c (R.curve.tr u Y) = N.act u (c Y) := by
  obtain ⟨s, dense⟩ := TopologicalSpace.exists_dense_seq Z
  filter_upwards [R.alg_le_above a, R.ext.eventually_forall_dom (R.curve.continuous_tr Y), eventually_countable_forall.2 fun n => R.eventually_tr a (s n)] with c m d e
  exact ⟨m, fun u => ⟨d u, congrFun (dense.equalizer (c.emb.continuous d (R.curve.continuous_tr Y)) (N.act.continuous m) (funext e)) u⟩⟩

theorem exists_net : ∃ (I : Type) (𝒰 : Ultrafilter I) (_ : Unbounded (𝒰 : Filter I)) (c : I → Copy L' L),
    (∀ {ι : Type} [Finite ι] (Y : L'.Sub ι), ∀ᶠ i in 𝒰, (c i).dom Y) ∧ (∀ {ι : Type} [Finite ι] (X : L.Sub ι), ∀ᶠ i in 𝒰, c i (R.ext X) = X) ∧
    ∀ {ι : Type} [Finite ι] {Y : L'.Sub ι}, R.curve.Alg Y →
      ∀ᶠ i in 𝒰, N.field (c i Y) ∧ ∀ u, (c i).dom (R.curve.tr u Y) ∧ c i (R.curve.tr u Y) = N.act u (c i Y) := by
  have := R.ext.neBot_copies R.keeps R.swaps
  let T := Σ n, L'.Sub (Fin n) × L.Sub (Fin n)
  choose c h using fun s : Finset T => (s.eventually_all.2 fun t _ => (R.ext.eventually_dom t.2.1).and <| (R.ext.eventually_fix t.2.2).and <|
    eventually_imp_distrib_left.2 (R.eventually_forall_tr (Y := t.2.1))).exists
  let l := (atTop : Filter (Finset T)) ×ˢ (atTop : Filter ℕ)
  have : Unbounded l := ⟨_, tendsto_snd⟩
  have ev (t : T) := (((eventually_ge_atTop {t}).prod_inl _).filter_mono (Ultrafilter.of_le l)).mono fun i m => h i.1 t (by simpa using m)
  have dom {ι : Type} [Finite ι] (Y : L'.Sub ι) : ∀ᶠ i : Finset T × ℕ in Ultrafilter.of l, (c i.1).dom Y :=
    (ev ⟨_, Y.reindex (Finite.equivFin ι), ⊥⟩).mono fun _ h => (Class.reindex_iff _).1 h.1
  refine ⟨_, .of l, inferInstance, (c ·.1), dom, fun {ι} _ X => ?_, fun {ι} _ Y a => ?_⟩ <;> have e := Finite.equivFin ι
  · filter_upwards [ev ⟨_, ⊥, X.reindex e⟩, dom (R.ext X)] with i h d
    simpa [d] using congrArg (reindex e.symm) h.2.1
  filter_upwards [ev ⟨_, Y.reindex e, ⊥⟩, dom Y] with i h d
  obtain ⟨m, k⟩ := h.2.2 (Class.reindex _ a)
  replace m : N.field (c i.1 Y) := (Class.reindex_iff N.field.toClass).1 ((c i.1).emb.map_reindex e d ▸ m)
  have d' u : (c i.1).dom (R.curve.tr u Y) := (Class.reindex_iff _).1 ((R.curve.tr u).map_reindex e a ▸ (k u).1)
  exact ⟨m, fun u => ⟨d' u, by simpa [d, d', a, m] using congrArg (reindex e.symm) (k u).2⟩⟩

def Index : Type := R.exists_net.choose

def net : Ultrafilter R.Index := R.exists_net.choose_spec.choose

instance : Unbounded (R.net : Filter R.Index) := R.exists_net.choose_spec.choose_spec.choose

def netCopy : R.Index → Copy L' L := R.exists_net.choose_spec.choose_spec.choose_spec.choose

variable {ι : Type} [Finite ι] {X : L.Sub ι} {Y : L'.Sub ι} {Ω : Lin} [Tensor Ω] (x x' : PPoint Neutral N.field.toClass Ω)

theorem net_dom (Y : L'.Sub ι) : ∀ᶠ i in R.net, (R.netCopy i).dom Y := R.exists_net.choose_spec.choose_spec.choose_spec.choose_spec.1 Y

theorem net_fix (X : L.Sub ι) : ∀ᶠ i in R.net, R.netCopy i (R.ext X) = X := R.exists_net.choose_spec.choose_spec.choose_spec.choose_spec.2.1 X

theorem net_forall_tr (a : R.curve.Alg Y) : ∀ᶠ i in R.net, N.field (R.netCopy i Y) ∧
    ∀ u, (R.netCopy i).dom (R.curve.tr u Y) ∧ R.netCopy i (R.curve.tr u Y) = N.act u (R.netCopy i Y) :=
  R.exists_net.choose_spec.choose_spec.choose_spec.choose_spec.2.2 a

theorem net_tr (a : R.curve.Alg Y) (u) : ∀ᶠ i in R.net, N.field (R.netCopy i Y) ∧ R.netCopy i (R.curve.tr u Y) = N.act u (R.netCopy i Y) :=
  (R.net_forall_tr a).mono fun _ h => ⟨h.1, (h.2 u).2⟩

def copied : Class L' where
  Mem Y := ∀ᶠ i in R.net, (R.netCopy i).emb.toPHom.preimage N.field.toClass Y
  top := .of_forall fun _ => Class.top _
  inf h h' := (h.and h').mono fun _ h => Class.inf _ h.1 h.2
  map h := h.mono fun _ => Class.map _
  comap h := h.mono fun _ => Class.comap _

theorem neutral_le_copiedConstants : Neutral ≤ R.copied := fun _ _ Y n => (R.net_dom Y).mono fun _ d => ⟨d, N.act.constants_le (Copy.neutral _ d n)⟩

theorem algebraic_le_copiedConstants : R.curve.Alg ≤ R.copied := fun _ _ Y a => ((R.net_dom Y).and (R.net_tr a 1)).mono fun _ h => ⟨h.1, h.2.1⟩

open scoped Classical in
def terms (Y : L'.Sub ι) (i : R.Index) : Ω.Sub ι := if (R.netCopy i).dom Y ∧ N.field (R.netCopy i Y) then x (R.netCopy i Y) else ⊥

instance : HasLim (K := fun _ => Ω) (R.terms x Y) := by
  obtain ⟨S, k, o⟩ := exists_on Y
  refine .of_on k fun i => ?_
  unfold terms; split_ifs with d
  exacts [x.on d.2 ((PPoint.ofPEmb (R.netCopy i).emb le_rfl (R.netCopy i).map_perm).on d.1 o), Class.bot _]

theorem terms_eq (h : R.copied Y) : ∀ᶠ i in R.net, (R.netCopy i).dom Y ∧ N.field (R.netCopy i Y) ∧ R.terms x Y i = x (R.netCopy i Y) :=
  Eventually.mono h fun _ h => ⟨h.1, h.2, ite_eq_left h⟩

def lift : PPoint Neutral R.copied (FieldUltrapower R.net Ω) where
  toFun Y := ulim R.net (R.terms x Y)
  le := R.neutral_le_copiedConstants
  rk_eq a := Maass.rk_ultralimit_eq (tendsto_nhds_of_eventually_eq ((R.terms_eq x a).mono fun i ⟨d, m, e⟩ => by rw [e, x.rk_eq m]; exact PartialRankEmbedding.rk_eq _ d))
  le_comap a b l := by
    rw [← Maass.ultralimit_comap]
    refine Maass.ultralimit_mono₄ (((R.terms_eq x a).and (R.terms_eq x b)).mono fun i ⟨⟨d, m, e⟩, d', m', e'⟩ => ?_)
    rw [e, e']
    exact x.le_comap m m' ((PPoint.ofPEmb (R.netCopy i).emb le_rfl (R.netCopy i).map_perm).le_comap d d' l)
  map_perm g Y a := by
    rw [← Maass.ultralimit_perm]
    refine ultralimit_congr₄ ((R.terms_eq x a).mono fun i ⟨d, m, e⟩ => ?_)
    rw [e]; simp [terms, (R.netCopy i).dom_perm g d, (R.netCopy i).map_perm g d, x.map_perm g m, m]
  map_map g _ n := by
    have a := R.neutral_le_copiedConstants n
    rw [← Maass.ultralimit_map₂]
    refine ultralimit_congr₄ (((R.terms_eq x a).and (R.terms_eq x (Class.map _ (f := g) a))).mono fun i ⟨⟨d, m, e⟩, _, _, e'⟩ => ?_)
    rw [e, e', ← x.map_map g (Copy.neutral _ d n), ← (R.netCopy i).emb.map_map g d]

theorem lift_ext (m : N.field X) : R.lift x (R.ext X) = udiag R.net Ω (x X) :=
  (ultralimit_congr₄ (((R.terms_eq x (R.algebraic_le_copiedConstants (R.alg m))).and (R.net_fix X)).mono fun i h => by rw [h.1.2.2, h.2])).trans (Maass.ulim_const_eq_ultrapowerDiagonal _)

theorem lift_const (h : ∀ X : L.Sub ι, Neutral X → x X = x' X) (n : Neutral Y) : R.lift x Y = R.lift x' Y := ultralimit_congr₄ <| .of_forall fun i => by
  unfold terms; split_ifs with d
  exacts [h _ (Copy.neutral _ d.1 n), rfl]

theorem lift_mem {F : SubField Ω} (h : ∀ X : L.Sub ι, Neutral X → F (x X)) (n : Neutral Y) : F.upow R.net (R.lift x Y) :=
  SubField.uprod_ultralimit <| .of_forall fun i => by
    unfold terms; split_ifs with d
    exacts [h _ (Copy.neutral _ d.1 n), Class.bot _]

def extend : R.curve.Valued (FieldUltrapower R.net Ω) :=
  (R.lift x).restrict (fun _ _ _ => R.curve.alg_of_const) (fun _ _ _ => R.curve.C.neutral) R.algebraic_le_copiedConstants

@[simp] theorem extend_apply : R.extend x Y = R.lift x Y := rfl

theorem meet_extend {s s' : Z} : R.curve.Meet (R.extend x) s (R.extend x') s' ↔
    ∀ (ι : Type) [Finite ι] (X : L.Sub ι), N.field X → x (N.act s X) = x' (N.act s' X) := by
  refine ⟨fun h _ _ X m => by simpa [R.tr_ext m, R.lift_ext _ (N.act.mem _ m)] using h _ (R.alg m), fun h _ _ Y a => ultralimit_congr₄ ?_⟩
  filter_upwards [R.terms_eq x (R.algebraic_le_copiedConstants (R.curve.alg_tr s a)), R.terms_eq x' (R.algebraic_le_copiedConstants (R.curve.alg_tr s' a)),
    R.net_tr a s, R.net_tr a s'] with i e e' t t'
  rw [e.2.2, e'.2.2, t.2, t'.2, h _ _ t.1]

theorem mem_periods_extend {u : Z} : u ∈ R.curve.periods (R.extend x) ↔ ∀ (ι : Type) [Finite ι] (X : L.Sub ι), N.field X → x (N.act u X) = x X := by
  simpa +contextual [Curve.Meet, Curve.mem_periods] using R.meet_extend x x (s := u) (s' := 1)

end GaussianFoundations.Integers.Realisation
