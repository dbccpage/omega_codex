import Gln.GaussianModel.Foundations.Integers.CoverAsCurve
import Gln.GaussianModel.Foundations.Limit.Extensions

noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Filter Topology Set Integers TopologicalSpace

structure Span (L' L : Lin) [World L'] [World L] where
  P : Lin
  [world : World P]
  i : Ext P L'
  j : Ext P L
  keeps : j.KeepsSlopes

attribute [instance] Span.world
variable {L L' : Lin} [World L] [World L'] {ι κ : Type} [Finite ι] [Finite κ]

namespace Span
variable (s : Span L' L)

def inv (Y : L'.Sub ι) : s.P.Sub ι := Function.invFun (s.i ·) Y

@[simp] theorem inv_apply (X : s.P.Sub ι) : s.inv (s.i X) = X := Function.leftInverse_invFun s.i.isometry.injective X

def Rel (Y : L'.Sub ι) (X : L.Sub ι) : Prop := ∃ Z, s.i Z = Y ∧ s.j Z = X

variable {s} in
theorem Rel.eq {Y : L'.Sub ι} {X} : s.Rel Y X → s.j (s.inv Y) = X := by rintro ⟨Z, rfl, rfl⟩; simp

theorem isClosed_rel : IsClosed {x : L'.Sub ι × L.Sub ι | s.Rel x.1 x.2} := by
  have : Isometry fun Z : s.P.Sub ι => (s.i Z, s.j Z) := .of_dist_eq (by simp [Prod.dist_eq])
  simpa [Rel, range, Prod.ext_iff] using this.isClosedEmbedding.isClosed_range

end Span

def spans (φ : Ext L L') : Filter (Span L' L) := countableGenerate <| range fun r : (Σ n, L'.Sub (Fin n)) × L.Sub Unit × L.Div =>
  {s | (∃ Z, s.i Z = r.1.2) ∧ s.Rel (φ r.2.1) r.2.1 ∧ ∃ U, s.i.div U = φ.div r.2.2 ∧ s.j.div U = r.2.2}

instance (φ : Ext L L') : CountableInterFilter (spans φ) := inferInstanceAs (CountableInterFilter (countableGenerate _))

theorem eventually_spans (φ : Ext L L') (Y : Σ n, L'.Sub (Fin n)) (X : L.Sub Unit) (V) :
    ∀ᶠ s in spans φ, (∃ Z, s.i Z = Y.2) ∧ s.Rel (φ X) X ∧ ∃ U, s.i.div U = φ.div V ∧ s.j.div U = V := CountableGenerateSets.basic ⟨(Y, X, V), rfl⟩

theorem eventually_range (φ : Ext L L') (Y : L'.Sub ι) : ∀ᶠ s in spans φ, ∃ Z, s.i Z = Y :=
  (eventually_spans φ ⟨_, Y.reindex (Finite.equivFin ι)⟩ ⊥ 0).mono fun _ ⟨⟨Z, e⟩, _⟩ => ⟨Z.reindex (Finite.equivFin ι).symm, by ext; simp [e]⟩

theorem neBot_spans [Integers.Large L] (φ : Ext L L') (k : φ.Keeps) (sw : (Neutral : Class L').HasSwaps) : (spans φ).NeBot :=
  forall_mem_nonempty_iff_neBot.1 fun Q h => by
    obtain ⟨S, l, c, h⟩ := mem_countableGenerate_iff.1 h
    have := c.to_subtype
    choose r e using fun t : S => l t.2
    obtain ⟨f, m⟩ := countable_iff_exists_subset_range.1 (countable_range r)
    let T : ℕ ⊕ ℕ → Σ ι : {ι : Type // Finite ι}, L'.Sub ι × L.Sub ι × L.Div :=
      Sum.elim (fun n => ⟨⟨Fin (f n).1.1, inferInstance⟩, (f n).1.2, (⊥ : L.Sub (Fin _)), 0⟩) fun n => ⟨⟨Unit, inferInstance⟩, (⊥ : L'.Sub Unit), (f n).2⟩
    obtain ⟨g, onto⟩ := exists_surjective_nat (ℕ ⊕ ℕ)
    have (n : ℕ) : Finite (T (g n)).1 := (T (g n)).1.2
    obtain ⟨P, _, i, j, -, -, kj, H⟩ := Integers.Large.copy φ k.slopes sw (fun n => (T (g n)).2.2.1) (fun n => (T (g n)).2.2.2) fun n => (T (g n)).2.1
    replace H := (onto.forall (p := fun x => haveI := (T x).1.2; (∃ Z, i Z = (T x).2.1) ∧ (∃ Z, i Z = φ (T x).2.2.1 ∧ j Z = (T x).2.2.1) ∧
      ∃ U, i.div U = φ.div (T x).2.2.2 ∧ j.div U = (T x).2.2.2)).2 H
    refine ⟨⟨P, i, j, kj⟩, h fun t k => (e ⟨t, k⟩).subset ?_⟩
    obtain ⟨n, e⟩ := m ⟨⟨t, k⟩, rfl⟩
    rw [← e]; exact ⟨(H (.inl n)).1, (H (.inr n)).2⟩

variable [Sheaves L'] [Places L'] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} (R : Realisation N L')

def Span.algebraic (s : Span L' L) : Class L' where
  Mem Y := R.curve.Alg Y ∧ ∃ X, N.field X ∧ ∀ u, s.Rel (R.curve.tr u Y) (N.act u X)
  top := ⟨by simp, ⊤, by simp, fun u => ⟨⊤, by simp⟩⟩
  inf := fun ⟨a, _, m, h⟩ ⟨b, _, n, k⟩ => ⟨Class.inf _ a b, _, N.field.inf m n, fun u => by
    obtain ⟨A, h⟩ := h u; obtain ⟨B, k⟩ := k u
    exact ⟨A ⊓ B, by simp only [Hom.map_inf, h, k, PHom.map_inf _ a b, PHom.map_inf _ m n, and_self]⟩⟩
  map {_ _ _ _ f _} := fun ⟨a, _, m, h⟩ => ⟨Class.map _ a, _, N.field.map (f := f) m, fun u => by
    obtain ⟨A, h⟩ := h u
    exact ⟨A.map f, by simp only [Hom.map_map, h, PHom.map_map _ f a, PHom.map_map _ f m, and_self]⟩⟩
  comap {_ _ _ _ f _} := fun ⟨a, _, m, h⟩ => ⟨Class.comap _ a, _, N.field.comap (f := f) m, fun u => by
    obtain ⟨A, h⟩ := h u
    exact ⟨A.comap f, by simp only [Hom.map_comap, h, PHom.map_comap _ f a, PHom.map_comap _ f m, and_self]⟩⟩

theorem Span.closed_algebraic (s : Span L' L) : (s.algebraic R).Closed := fun ι _ => IsSeqClosed.isClosed fun Y Y₀ h t => by
  choose a X m h using h
  obtain ⟨A, rfl⟩ := (s.i.isometry (ι := ι)).isClosedEmbedding.isClosed_range.mem_of_tendsto t
    (.of_forall fun n => (h n 1).imp fun _ h => by simpa using h.1)
  have t' : Tendsto X atTop (𝓝 (s.j A)) := tendsto_iff_dist_tendsto_zero.2 <| (tendsto_iff_dist_tendsto_zero.1 t).congr fun n => by
    obtain ⟨B, p, q⟩ := h n 1
    rw [R.curve.tr_one] at p; rw [N.act.one_apply (m n)] at q; simp [← p, ← q]
  have alg : R.curve.Alg (s.i A) := (R.curve.closed_alg ι).mem_of_tendsto t (.of_forall a)
  have mem : N.field (s.j A) := (N.field.closed ι).mem_of_tendsto t' (.of_forall m)
  exact ⟨alg, _, mem, fun u => s.isClosed_rel.mem_of_tendsto (Tendsto.prodMk_nhds
    (((R.curve.tr u).continuousOn _ alg).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨t, .of_forall a⟩))
    (((N.act u).continuousOn _ mem).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨t', .of_forall m⟩))) (.of_forall (h · u))⟩

theorem eventually_algebraic {Y : L'.Sub ι} (a : R.curve.Alg Y) : ∀ᶠ s in spans R.ext, s.algebraic R Y := by
  let P : Class L' := {
    Mem Y := ∀ᶠ s in spans R.ext, Span.algebraic R s Y
    top := .of_forall fun _ => Class.top _
    inf h k := by filter_upwards [h, k] with s using Class.inf _
    map h := by filter_upwards [h] with s using Class.map _
    comap h := by filter_upwards [h] with s using Class.comap _ }
  refine R.curve.alg_le (P := P) (fun ι _ => IsSeqClosed.isClosed fun _ _ h t => by
      filter_upwards [(eventually_countable_forall (l := spans R.ext)).2 h] with s h using (s.closed_algebraic R ι).mem_of_tendsto t (.of_forall h)) (fun ι _ Y c => ?_) (fun g z => ?_) a
  · filter_upwards [eventually_range R.ext Y] with s ⟨A, e⟩
    have n : Neutral (s.j A) := s.j.neutral_iff.2 (s.i.neutral_iff.1 (e ▸ R.curve.C.neutral c))
    exact ⟨R.curve.alg_of_const c, _, N.act.constants_le n, fun u => ⟨A, e.trans (R.curve.tr_const c).symm, (N.act.const u n).symm⟩⟩
  · obtain ⟨A, m, e⟩ := R.code
    obtain ⟨f, d⟩ := exists_dense_seq Z
    filter_upwards [eventually_countable_forall.2 fun n => eventually_spans R.ext ⟨0, ⊥⟩ (N.act (f n) A) 0] with s h
    refine ⟨by simp, _, N.field.perm_mem g (N.act.mem z m), fun u => ?_⟩
    obtain ⟨B, p, q⟩ := d.induction_on (p := fun u => s.Rel (R.ext (N.act u A)) (N.act u A)) (z * u)
      (s.isClosed_rel.preimage ((R.ext.continuous.comp (N.act.continuous m)).prodMk (N.act.continuous m))) fun n => (h n).2.1
    exact ⟨perm g B, by rw [Ext.map_perm, p, R.curve.tr_perm, R.curve.tr_code, e], by rw [Ext.map_perm, q, (N.act u).map_perm g (N.act.mem z m), N.act.apply_apply _ _ m]⟩

theorem exists_span [Integers.Large L] {S : Set (L'.Sub ι)} (sep : IsSeparable S) {α : Type} [Countable α] (V : α → L.Div) : ∃ s : Span L' L,
    (∀ a, ∃ U, s.i.div U = R.ext.div (V a) ∧ s.j.div U = V a) ∧ (∀ Y ∈ S, s.i (s.inv Y) = Y) ∧
      ∀ Y ∈ S, R.curve.Alg Y → N.field (s.j (s.inv Y)) ∧ ∀ u, N.act u (s.j (s.inv Y)) = s.j (s.inv (R.curve.tr u Y)) := by
  obtain ⟨A, a, ca, da⟩ := (sep.mono (sep_subset S (R.curve.Alg ·))).exists_countable_dense_subset
  obtain ⟨B, cb, db⟩ := sep
  have := neBot_spans R.ext R.keeps R.swaps
  obtain ⟨s, div, hb, ha⟩ := ((eventually_countable_forall.2 fun a => eventually_spans R.ext ⟨0, ⊥⟩ ⊥ (V a)).and <|
    ((eventually_countable_ball cb).2 fun Y _ => eventually_range R.ext Y).and <| (eventually_countable_ball ca).2 fun Y m => eventually_algebraic R (a m).2).exists
  refine ⟨s, fun a => (div a).2.2, fun Y m => ?_, fun Y m alg => ?_⟩
  · obtain ⟨X, rfl⟩ := closure_minimal hb (s.i.isometry (ι := ι)).isClosedEmbedding.isClosed_range (db m); simp
  obtain ⟨-, X, x, h⟩ := closure_minimal ha (s.closed_algebraic R ι) (da ⟨m, alg⟩)
  obtain rfl : s.j (s.inv Y) = X := by simpa [x] using (h 1).eq
  exact ⟨x, fun u => (h u).eq.symm⟩

end GaussianFoundations.Motives.GaloisCurveConstruction
