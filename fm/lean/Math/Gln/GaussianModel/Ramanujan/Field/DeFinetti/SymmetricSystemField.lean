import Gln.GaussianModel.Ramanujan.Field.DeFinetti.SymmetricSites
import Gln.GaussianModel.Ramanujan.Field.Spaces.Rank
import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.DeFinetti
import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.FactorExchanges.FromGenerators
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Converse.Main
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Ultrapower

noncomputable section
namespace RamanujanBound.DeFinettiTheory
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv SteinbergRankThree.Bundles SteinbergRankThree.Bundles.DeFinettiTheory
open GaussianFoundations.Laurent (Op OpField OpHom)

section
variable {M F : Lin} [Sited M] [Tensor F] {Y : System M} {φ : Lax M F}

theorem turn_eq_image {N : Lin} (r : Op N) (P) : turn r.graph P = (toMap r).image P := by ext; simp [Op.mem_turn_graph]

theorem turnHom_apply {N : Lin} {θ : Op N} (u : IsUnit θ) {ι : Type} [Finite ι] (X : N.Sub ι) : turnHom u X = turn θ.graph X := rfl

theorem smul_mem (Y : System M) (g : Perm Site) {r} (m : r ∈ Y.ring) : g • r ∈ Y.ring :=
  Subring.closure_le (t := Y.ring.comap (MulSemiringAction.toRingHom _ (Op M) g)) |>.2
    (by rintro _ ⟨_, c, m⟩; exact Subring.subset_closure ⟨_, c.image g, Y.gen_copy g _ m⟩) m

theorem exists_swaps (k : Y.exact.Keeps φ) (h : ∀ {ι : Type} [Finite ι] (g) (X : M.Sub ι), φ (perm g X) = perm g (φ X)) (inner : Inner Y) :
    ∃ E : SubField F, E.Swaps E ∧ (∀ r, E (k.hom r).graph) ∧ (∀ P : M.Sub Unit, Y.exact P → E (φ P)) := by
  let A : Y.ring ⊕ {P : M.Sub Unit // Y.exact P} → M.Sub (Unit ⊕ Unit) := Sum.elim (·.1.graph) (·.1.pow _)
  refine ⟨.gen fun a => φ (A a), swaps_gen fun g R c f t => ?_, fun r => ?_, fun P p => ?_⟩
  · obtain ⟨θ, u, o, e⟩ := inner g R c f (.pi fun p : t => perm p.1.1 (A p.1.2))
    have b := Op.isUnit_iff_bijective.1 u
    have im {P : M.Sub Unit} (p : Y.exact P) (e : turn θ.1.graph P = perm g P) : turn (k.hom θ).graph (φ P) = perm g (φ P) := by
      rw [turn_eq_image] at e ⊢
      rw [← k.image_eq θ p (by simpa [Op.ker_eq_bot.2 b.1] using Y.exact_bot) (e ▸ Y.exact.copy g p), e, h]
    have v : IsUnit (k.hom θ) := by
      have : (k.hom θ).range = ⊤ := by
        convert im Y.exact.top ((turnHom u).map_top.trans (by simp)) using 1 <;> ext <;> simp [Op.mem_turn_graph, Laurent.exists_unit_fun, Laurent.unit_fun_eq]
      exact Op.isUnit_iff_bijective.2 ⟨Op.ker_eq_bot.1 (rk_eq_zero.1 (by rw [Op.rk_ker, ← Op.rk_range, this]; simp)), Op.range_eq_top.1 this⟩
    refine ⟨_, v, ?_, ?_, fun ⟨q, a⟩ m => ?_⟩
    · rw [k.hom_apply, k.graph_op]; exact SubField.gen_self (fun a => φ (A a)) (.inl θ)
    · obtain ⟨T, l, c, e⟩ := o; exact ⟨T, l, c, fun g f => by rw [k.hom_apply, k.graph_op, ← h, e g f]⟩
    have part (X : t → M.Sub (Unit ⊕ Unit)) : (Lin.Sub.pi X).map (.pull (⟨_, m⟩, ·)) = X ⟨_, m⟩ := by
      classical
      refine le_antisymm (map_le_iff.2 fun x h => by simpa using mem_pi.1 h _) fun x h => ⟨fun p => if p.1 = ⟨_, m⟩ then x p.2 else 0, mem_pi.2 fun p => ?_, by simp⟩
      by_cases e : p = ⟨_, m⟩ <;> simp [e, h]
    replace e : turnHom u (perm q (A a)) = perm g (perm q (A a)) := by
      rw [← part fun p => perm p.1.1 (A p.1.2), Hom.map_map, Hom.map_map]; exact congrArg _ e
    rw [← h]
    obtain r | ⟨P, p⟩ := a
    · have e := (Op.turn_graph u (x := q • r.1) (y := g • q • r.1)).1 (by simpa [A, turnHom_apply] using e)
      have := congrArg k.hom (show θ * ⟨_, smul_mem Y q r.2⟩ = ⟨_, smul_mem Y g (smul_mem Y q r.2)⟩ * θ from Subtype.ext e)
      rw [map_mul, map_mul, ← Op.turn_graph v] at this; simpa [A, k.graph_op, h] using this
    · have := im (Y.exact.copy q p) (by ext x; simpa [A, Unique.forall_iff, ← turnHom_apply u] using congr((fun _ => x ()) ∈ $e))
      change turnHom v _ = _ at this ⊢; simp only [A, Sum.elim_inr, Lax.map_pow, this]
  · rw [k.hom_apply, k.graph_op]; exact SubField.gen_self (fun a => φ (A a)) (.inl r)
  · convert Class.comap _ (f := .pull fun _ => ()) (SubField.gen_self (fun a => φ (A a)) (.inr ⟨P, p⟩)); ext; simp [A]

end

variable {N L L' : Lin} [Ranked N] {X : Type} [MulAction (Perm Site) X] (Y : Symmetric N) (f : X → Op N)

theorem map_lift {X A B : Type*} [Ring A] [Ring B] (φ : A →+* B) (f : X → A) (w) : φ (FreeRing.lift f w) = FreeRing.lift (fun x => φ (f x)) w := by
  induction w <;> simp [*]

structure Realises [Sited L] (A : X → Op L) : Prop where
  smul (g : Perm Site) (x) : A (g • x) = g • A x
  rel (w) : FreeRing.lift f w = 0 → FreeRing.lift A w = 0
  norm (x) {S : Set Site} : S.Countable → (fun g : Perm Site => (f (g • x)).range) ∈ Y.test S →
    (fun g : Perm Site => (f (g • x)).ker) ∈ Y.test S → ‖A x‖ = ‖f x‖

variable {Y f}

theorem realises_map [Sited L] [Sited L'] (σ : SitedFieldEmbedding L L') {A : X → Op L} : Realises Y f (fun x => Op.mapHom σ.toHom (A x)) ↔ Realises Y f A := by
  have j := op_map_injective σ.toEmb
  have a (g : Perm Site) (x) : g • Op.mapHom σ.toHom x = Op.mapHom σ.toHom (g • x) := Op.graph_inj.1 (by simp)
  have b (x) : ‖Op.mapHom σ.toHom x‖ = ‖x‖ := by simp [← Op.rk_range]
  constructor <;> exact fun ⟨p, q, r⟩ => ⟨by simpa only [a, j.eq_iff] using p, by simpa only [← map_lift, map_eq_zero_iff _ j] using q, by simpa only [b] using r⟩

variable (m : ∀ x, ∃ S : Set Site, S.Countable ∧ (fun g : Perm Site => f (g • x)) ∈ Y.gen S)
include m

theorem exists_subField : ∃ (F : Lin) (_ : Tensor F) (_ : Complete F) (E : SubField F) (A : X → Op F), E.Swaps E ∧ (∀ x, E (A x).graph) ∧ Realises Y f A := by
  obtain ⟨M, _, i, e⟩ := Y.isOrbits.exists_sited
  replace e : Y.Onto i := @e
  choose a q using fun x => (m x).elim fun _ o => e.gen o.1 o.2
  have r (x) : (a x).1.map i.toHom = f x := by simpa using q x 1
  obtain ⟨F, _, _, φ, h, k, -⟩ := (Y.system i).exact.exists_field isClosed_univ trivial (by simp)
  obtain ⟨E, swaps, op, -⟩ := exists_swaps k h e.inner
  refine ⟨F, _, ‹_›, E, fun x => k.hom (a x), swaps, fun _ => op _, fun g x => Op.graph_inj.1 ?_, fun w z => ?_, fun x S c u v => ?_⟩
  · simp [-Op.graph_inj, k.graph_op, map_injective i ((r _).trans (q x g).symm), h]
  · rw [← map_lift, show FreeRing.lift a w = 0 from Subtype.ext (op_map_injective i ?_), map_zero]
    exact (map_lift ((Op.mapHom i.toHom).comp (Subring.subtype _)) a w).trans (.trans (by simpa [r]) (map_zero _).symm)
  simp only [← q, Op.range_map, Op.ker_map, Op.range_smul, Op.ker_smul] at u v
  have t {L : Lin} (x : Op L) : (toMap x).image ⊤ = x.range := by ext; simp [Laurent.exists_unit_fun, Laurent.unit_fun_eq]
  replace u := (Y.system i).exact_test c (.inr u)
  have := k.image_eq (a x) (Y.system i).exact.top (by simpa using (Y.system i).exact_test c (.inr v)) (by rwa [t])
  rw [φ.map_top, t, t] at this
  rw [← Op.rk_range, ← this, k.rk_eq u, ← r, ← Op.rk_range, Op.range_map, i.rk_eq]

omit m in
theorem exists_ringHom_of_rel {X R A B : Type*} [Ring R] [Ring A] [Ring B] {f : X → A} {g : X → B} (h : ∀ w, FreeRing.lift f w = 0 → FreeRing.lift g w = 0)
    (e : R → X) (ρ : R →+* A) (k : ∀ a, f (e a) = ρ a) : ∃ j : R →+* B, ∀ a, j a = g (e a) := by
  replace h (v w) (z : FreeRing.lift f v = FreeRing.lift f w) : FreeRing.lift g v = FreeRing.lift g w := by simpa [sub_eq_zero, z] using h (v - w)
  exact ⟨.mk' ⟨⟨fun a => g (e a), by simpa [k] using h (.of (e 1)) 1⟩, fun a b => by simpa [k] using h (.of (e (a * b))) (.of (e a) * .of (e b))⟩
    fun a b => by simpa [k] using h (.of (e (a + b))) (.of (e a) + .of (e b)), fun _ => rfl⟩

theorem exists_products {R : Type} [OpField R] (e : R → X) (s : ∀ (g : Perm Site) a, e (g • a) = g • e a) (ρ : R →+* Op N) (k : ∀ a, f (e a) = ρ a) :
    ∃ (L : Lin) (_ : Tensor L) (_ : Complete L) (_ : Laurent.Products L) (A : X → Op L), Realises Y f A := by
  obtain ⟨F, _, _, E, A, swaps, mem, h⟩ := exists_subField m
  obtain ⟨j, q⟩ := exists_ringHom_of_rel h.rel e ρ k
  obtain ⟨σ, t⟩ := exists_fEmb_of_dense (a := (Laurent.toOp R).toRingHom) (b := j) Laurent.toOp_surjective.denseRange
    (fun x => by rw [norm_action, norm_action]) fun g x => ⟨g • x, by simp, by rw [q, q, s, h.smul]⟩
  have rich : E.Rich := ⟨fun ι _ _ => by
    obtain ⟨Φ, p, -⟩ := (Laurent.Products.out (L := Laurent.lin R)).packings ι
    refine ⟨_, p.hom σ.toHom, Laurent.mem_of_graphs (P := E.toClass.preimage σ.toHom) (Laurent.toOp_surjective.forall.2 fun a => ?_) Φ⟩
    exact Class.preimage_apply.2 ((t a).symm ▸ q a ▸ mem _), swaps⟩
  obtain ⟨L, _, _, _, ⟨τ⟩⟩ := Laurent.exists_products (SubField.Rich.of_image (F := ⊤) E.incl (by rwa [← SitedFieldEmbedding.range, E.range_incl]))
  have lift (x) : ∃ y, Op.mapHom E.incl.toHom y = A x := by
    obtain ⟨X, e⟩ := E.exists_incl (mem x)
    obtain ⟨x, rfl⟩ := (Op.exists_graph (Γ := X)).2 ⟨E.incl.eq_iff.1 (by simp [e]), E.incl.eq_iff.1 (by simp [e])⟩
    exact ⟨x, Op.graph_inj.1 (by simpa using e)⟩
  choose B b using lift
  exact ⟨L, _, ‹_›, ‹_›, _, (realises_map τ).2 ((realises_map E.incl (A := B)).1 (by simpa only [b]))⟩

end RamanujanBound.DeFinettiTheory
