import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.ExactMaps
import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.SymmetricSites
import Gln.GaussianModel.Foundations.Classes.GeneratedClasses

noncomputable section
namespace RamanujanBound.DeFinettiTheory
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Equiv Filter SteinbergRankThree.Bundles.DeFinettiTheory
open GaussianFoundations.Laurent (Op)

variable {M N : Lin} {ι : Type} [Finite ι] {S : Set Site}

def stable (r : Op N) : Class N where
  Mem X := ∀ x ∈ X, (fun k => r (x k)) ∈ X
  top _ _ := trivial
  inf a b x m := ⟨a x m.1, b x m.2⟩
  map {_ _ _ _ f _} a := fun _ ⟨x, m, e⟩ => ⟨_, a x m, funext fun k => e ▸ f.app_natural (r : N.M →+ N.M) x k⟩
  comap {_ _ _ _ f _} a x m := mem_comap.2 (by convert a _ m using 1; exact funext (f.app_natural (r : N.M →+ N.M) x))

theorem onMap_toMap (φ : Hom M N) (r : Op M) : φ.onMap (toMap r) = toMap (r.map φ) :=
  Lin.Map.graph_injective (by rw [← φ.map_graph, graph_toMap, graph_toMap, Op.graph_map])

theorem stable_iff {r : Op N} {P} : stable r P ↔ (toMap r).image P ≤ P := by
  rw [Lin.Map.image_le_iff, SetLike.le_def]; simp [stable]

def turnHom {θ : Op N} (u : IsUnit θ) : Hom N N :=
  have n {ι κ} (f : Mat ι κ) (x : ι → N.M) := funext (f.app_natural (θ : N.M →+ N.M) x)
  .mk' (fun X => turn θ.graph X) (by simp [Op.turn_eq_iff u, Op.apply_mem_turn u])
    (fun f X => by ext; simp only [AddMonoidHom.coe_coe] at n; simp [Op.mem_turn_graph, n])
    fun f X => by simp only [AddMonoidHom.coe_coe] at n; simp [Op.turn_eq_iff u, Op.apply_mem_turn u, n]

theorem stable_graph {r s : Op N} : stable r s.graph ↔ Commute r s :=
  ⟨fun h => Op.ext fun a => (mem_graph.1 (h (Sum.elim (fun _ => a) fun _ => s a) (mem_graph.2 rfl))).symm,
    fun h x m => mem_graph.2 (mem_graph.1 m ▸ congr($h (x (.inl ()))).symm)⟩

variable [Ranked N]

theorem rk_turn_graph {θ : Op N} (u : IsUnit θ) (X : N.Sub ι) : rk (turn θ.graph X) = rk X := by
  rw [← (((Lin.Map.ofMat (.pull (·, ()))).comp ((toMap θ).right ι)).comp (.ofMat (.pull Prod.fst))).rk_image_eq X]
  · congr 1; ext; simp [Op.mem_turn_graph]
  · exact fun _ _ => by simp [funext_iff, (Op.isUnit_iff_bijective.1 u).1.eq_iff]

theorem map_injective [Ranked M] (i : Emb M N) : Function.Injective (Op.map i.toHom) := fun _ _ e => by simpa using congr(Op.graph $e)

theorem stable_map [Ranked M] (i : Emb M N) {r : Op M} {P : M.Sub Unit} : stable (r.map i.toHom) (i P) ↔ stable r P := by
  rw [stable_iff, stable_iff, ← onMap_toMap, ← i.map_image, i.le_iff]

variable (N) in
structure Symmetric where
  gen : Set Site → Set (Perm Site → Op N)
  test : Set Site → Set (Perm Site → N.Sub Unit)
  gen_mono : Monotone gen
  test_mono : Monotone test
  gen_copy {S : Set Site} (h : Perm Site) : ∀ r ∈ gen S, (fun g => r (g * h)) ∈ gen (h '' S)
  test_copy {S : Set Site} (h : Perm Site) : ∀ P ∈ test S, (fun g => P (g * h)) ∈ test (h '' S)
  gen_fixed {S : Set Site} {g : Perm Site} : (∀ s ∈ S, g s = s) → ∀ r ∈ gen S, r g = r 1
  test_fixed {S : Set Site} {g : Perm Site} : (∀ s ∈ S, g s = s) → ∀ P ∈ test S, P g = P 1
  top (S : Set Site) : (fun _ => ⊤) ∈ test S
  commute {S T : Set Site} : Disjoint S T → ∀ r ∈ gen S, ∀ r' ∈ gen T, Commute (r 1) (r' 1)
  stable {S T : Set Site} : Disjoint S T → ∀ r ∈ gen S, ∀ P ∈ test T, stable (r 1) (P 1)
  apart {S T : Set Site} : Disjoint S T → ∀ P ∈ test S, ∀ Q ∈ test T, P ⊓ Q ∈ test (S ∪ T) ∧ P ⊔ Q ∈ test (S ∪ T) ∧ rk (P 1 ⊓ Q 1) = rk (P 1) * rk (Q 1)
  inner (g : Perm Site) {R : Set Site} : R.Countable → (∀ s ∈ R, g s = s) → ∃ l : Filter (Perm Site → Op N),
    (∃ᶠ θ in l, IsUnit (θ 1) ∧ ∃ S ⊆ Rᶜ, S.Countable ∧ θ ∈ gen S) ∧ ∀ S : Set Site, S.Countable →
      (∀ r ∈ gen S, ∀ᶠ θ in l, θ 1 * r 1 = r g * θ 1) ∧ ∀ P ∈ test S, ∀ᶠ θ in l, turn (θ 1).graph (P 1) = P g

namespace Symmetric

variable (Y : Symmetric N)

inductive Orbit : ∀ {ι : Type} [Finite ι], (Perm Site → N.Sub ι) → Prop
  | gen {S : Set Site} {r} : S.Countable → r ∈ Y.gen S → Orbit fun g => (r g).graph
  | test {S : Set Site} {P} : S.Countable → P ∈ Y.test S → Orbit P
  | top {ι : Type} [Finite ι] : Orbit fun _ => (⊤ : N.Sub ι)
  | inf {ι : Type} [Finite ι] {X Z : Perm Site → N.Sub ι} : Orbit X → Orbit Z → Orbit fun g => X g ⊓ Z g
  | map {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X} : Orbit X → Orbit fun g => (X g).map f
  | comap {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X} : Orbit X → Orbit fun g => (X g).comap f

variable {Y} {X : Perm Site → N.Sub ι}

theorem Orbit.inner (h : Y.Orbit X) (g : Perm Site) {R : Set Site} (c : R.Countable) (f : ∀ s ∈ R, g s = s) :
    ∃ θ, (IsUnit (θ 1) ∧ ∃ S ⊆ Rᶜ, S.Countable ∧ θ ∈ Y.gen S) ∧ turn (θ 1).graph (X 1) = X g := by
  obtain ⟨l, fr, ev⟩ := Y.inner g c f
  suffices ∀ᶠ θ in l, ∀ u : IsUnit (θ 1), turnHom u (X 1) = X g from (fr.and_eventually this).exists.imp fun _ h => ⟨h.1, h.2 h.1.1⟩
  induction h with
  | gen c m => exact ((ev _ c).1 _ m).mono fun _ e u => (Op.turn_graph u).2 e
  | test c m => exact ((ev _ c).2 _ m).mono fun _ e _ => e
  | top => simp
  | inf _ _ a b => filter_upwards [a, b] with _ a b u; simp [a u, b u]
  | map _ a => filter_upwards [a] with _ a u; simp [a u]
  | comap _ a => filter_upwards [a] with _ a u; simp [a u]

theorem Orbit.eventually (h : Y.Orbit X) : ∀ᶠ S in Site.large, ∀ P : Families fun _ : Perm Site => N,
    (∀ r ∈ Y.gen S, P fun g => (r g).graph) → (∀ X ∈ Y.test S, P X) → P X := by
  induction h with
  | gen c m => exact (Site.eventually_subset c).mono fun _ l _ h _ => h _ (Y.gen_mono l m)
  | test c m => exact (Site.eventually_subset c).mono fun _ l _ _ h => h _ (Y.test_mono l m)
  | top => exact .of_forall fun _ P _ _ => P.top
  | inf _ _ a b => exact (a.and b).mono fun _ h P x y => P.inf (h.1 P x y) (h.2 P x y)
  | map _ a => exact a.mono fun _ h P x y => P.map (h P x y)
  | comap _ a => exact a.mono fun _ h P x y => P.comap (h P x y)

variable (Y)

theorem isOrbits : IsOrbits ⟨Y.Orbit, .top, .inf, .map, .comap⟩ where
  mul k h := by
    induction h with
    | gen c m => exact .gen (c.image k) (Y.gen_copy k _ m)
    | test c m => exact .test (c.image k) (Y.test_copy k _ m)
    | top => exact .top
    | inf _ _ a b => exact .inf a b
    | map _ a => exact .map a
    | comap _ a => exact .comap a
  rk_eq {ι _ X} h g := by
    obtain ⟨θ, ⟨u, -⟩, e⟩ := Orbit.inner h g Set.countable_empty (by simp)
    rw [← e, rk_turn_graph u]
  support h := (Site.exists_large (Orbit.eventually h)).imp fun _ ⟨c, h⟩ => ⟨c, fun g f =>
    h ⟨fun X => X g = X 1, rfl, congrArg₂ _, congrArg _, congrArg _⟩ (fun r m => congrArg _ (Y.gen_fixed f r m)) (Y.test_fixed f)⟩

variable [Sited M] (i : Emb M N)

def system : System M where
  gen S := {r | (fun g : Perm Site => (g • r).map i.toHom) ∈ Y.gen S}
  test S := {P | P = ⊥ ∨ (fun g => i (perm g P)) ∈ Y.test S}
  gen_mono _ _ l _ m := Y.gen_mono l m
  test_mono _ _ l _ m := m.imp_right (Y.test_mono l ·)
  gen_copy g _ m := by simpa [mul_smul] using Y.gen_copy g _ m
  test_copy g _ m := m.imp (by simp +contextual) fun m => by simpa [perm_mul] using Y.test_copy g _ m
  top S := .inr (by simpa using Y.top S)
  bot _ := .inl rfl
  commute d _ a _ b := map_injective i (by simpa only [one_smul, ← Op.mapHom_apply, map_mul] using (Y.commute d _ a _ b).eq)
  stable d p r m := p.elim (fun e => e ▸ (RamanujanBound.DeFinettiTheory.stable r).bot) fun p => (stable_map i).1 (by simpa using Y.stable d _ m _ p)
  apart {S T P Q} d p q := by
    obtain rfl | p := p; simpa using q.imp_right (Y.test_mono Set.subset_union_right ·)
    obtain rfl | q := q; simp [Y.test_mono Set.subset_union_left p]
    have ⟨a, b, c⟩ := Y.apart d _ p _ q
    exact ⟨.inr (by simpa [Pi.inf_def] using a), .inr (by simpa [Pi.sup_def] using b), by simpa [-Hom.map_inf, ← i.map_inf] using c⟩

def Onto : Prop := ∀ ⦃ι : Type⦄ [Finite ι] (X : Perm Site → N.Sub ι), Y.Orbit X ↔ ∃ Z, ∀ g, i (perm g Z) = X g

def _root_.RamanujanBound.DeFinettiTheory.Inner (Y : System M) : Prop := ∀ (g : Perm Site) (R : Set Site), R.Countable → (∀ s ∈ R, g s = s) →
  ∀ ⦃ι : Type⦄ [Finite ι] (X : M.Sub ι), ∃ θ : Y.ring, IsUnit θ.1 ∧ On Rᶜ θ.1.graph ∧ turn θ.1.graph X = perm g X

namespace Onto

variable {Y i} (h : Y.Onto i)
include h

theorem gen {r} (c : S.Countable) (m : r ∈ Y.gen S) : ∃ x : (Y.system i).ring, ∀ g : Perm Site, (g • x.1).map i.toHom = r g := by
  obtain ⟨X, e⟩ := (h _).1 (.gen c m)
  have := perm_one X ▸ e 1
  obtain ⟨x, rfl⟩ := (Op.exists_graph (Γ := X)).2 (by simp only [← i.eq_iff]; simp [this])
  have q (g : Perm Site) : (g • x).map i.toHom = r g := Op.graph_inj.1 (by simp [-Op.graph_inj, e])
  exact ⟨⟨x, Subring.subset_closure ⟨S, c, by simpa [system, q]⟩⟩, q⟩

theorem test {P} (c : S.Countable) (m : P ∈ Y.test S) : ∃ X, (Y.system i).exact X ∧ ∀ g, i (perm g X) = P g :=
  ((h _).1 (.test c m)).imp fun _ e => ⟨System.exact_test _ c (.inr (by simpa only [e])), e⟩

theorem inner : Inner (Y.system i) := fun g R c f ι _ X => by
  obtain ⟨θ, ⟨u, S, l, c, m⟩, e⟩ := ((h _).2 ⟨X, fun _ => rfl⟩).inner g c f
  obtain ⟨x, q⟩ := h.gen c m
  rw [← q, one_smul] at u e
  refine ⟨x, ?_, ⟨S, l, c, fun g f => ?_⟩, i.eq_iff.1 (by simpa using e)⟩
  · simp only [Op.isUnit_iff_bijective, Function.Bijective, ← Op.ker_eq_bot, ← Op.range_eq_top, ← i.eq_iff] at u ⊢; simpa using u
  · rw [← Op.graph_smul, map_injective i ((q g).trans ((Y.gen_fixed f _ m).trans (q 1).symm)), one_smul]

end Onto
end Symmetric
end RamanujanBound.DeFinettiTheory
