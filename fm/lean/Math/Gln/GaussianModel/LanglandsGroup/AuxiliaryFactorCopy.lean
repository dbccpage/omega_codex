import Gln.GaussianModel.LanglandsGroup.Statement
import Gln.GaussianModel.Foundations.Limit.Blocks
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.CountableParts

noncomputable section
namespace LanglandsGroupTheory.Spectator
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent GaussianFoundations.Limit Filter Equiv Statement
open GaussianFoundations.Nullstellensatz (Family Term)

variable {L : Lin} [World L] {ι : Type} [Finite ι] {X : L.Sub ι} {V : ℕ → Type} {J : Type} {s : Site} {S T : Finset Site}

def blocks (g : Perm Site) : Perm Site := cell.permCongr (g.prodCongr (.refl _))

@[simp] theorem blocks_cell (g s t) : blocks g (cell (s, t)) = cell (g s, t) := by simp [blocks]

@[simp] theorem index_cell_eq_fst (p) : owner (cell p) = p.1 := by simp [owner]

theorem turn_mul (x y : Op L) (X : L.Sub ι) : turn (x * y).graph X = turn x.graph (turn y.graph X) := by
  ext; simp only [Op.mem_turn_graph, exists_exists_and_eq_and]; rfl

theorem turn_off {x : Op L} (u : IsUnit x) (i : Indep X x.graph) : turn x.graph X = X :=
  eq_of_le_of_rk_le (fun _ m => by obtain ⟨v, h, rfl⟩ := Op.mem_turn_graph.1 m; exact Op.apply_mem i h) ((Op.turnEmb u).rk_eq X).ge

variable (L) in
structure Turns where
  θ : Site → Op L
  unit (s : Site) : IsUnit (θ s)
  neutral (s : Site) : Neutral (θ s).graph
  on (s : Site) : On {x | owner x = s} (θ s).graph
  smul (g) (s : Site) : blocks g • θ s = θ (g s)

namespace Turns
variable (t : Turns L)

theorem commute (a b) : Commute (t.θ a) (t.θ b) := by
  obtain rfl | n := eq_or_ne a b
  · rfl
  refine ((Op.turn_graph (t.unit a)).1 (turn_off (t.unit a) ⟨_, t.on b, On.mono (t.on a) fun x h k => n (h.symm.trans k)⟩))

def prod (S : Finset Site) : Op L := S.noncommProd t.θ fun a _ b _ _ => t.commute a b

theorem prod_insert (n : s ∉ S) : t.prod (insert s S) = t.θ s * t.prod S := Finset.noncommProd_insert_of_notMem _ _ _ _ n

theorem prod_insert' (n : s ∉ S) : t.prod (insert s S) = t.prod S * t.θ s := Finset.noncommProd_insert_of_notMem' _ _ _ _ n

theorem isUnit (S) : IsUnit (t.prod S) := Finset.noncommProd_induction _ _ _ IsUnit (fun _ _ => .mul) isUnit_one fun s _ => t.unit s

def emb (S : Finset Site) : Emb L L := Op.turnEmb (t.isUnit S)

theorem mem {P : Class L} (h : ∀ s ∈ S, P (t.θ s).graph) (x : P X) : P (t.emb S X) :=
  P.turn (Finset.noncommProd_induction _ _ _ (fun x : Op L => P x.graph)
    (fun _ _ a b => by rw [Op.graph_mul]; exact P.relComp a b) (by rw [Op.graph_one]; exact P.relOfMat) h) x

theorem perm_emb (g S) (X : L.Sub ι) : perm (blocks g) (t.emb S X) = t.emb (S.image g) (perm (blocks g) X) := by
  have : blocks g • t.prod S = t.prod (S.image g) := by
    induction S using Finset.induction with
    | empty => exact smul_one (N := Op L) (blocks g)
    | insert s S n h => rw [Finset.image_insert, t.prod_insert n, t.prod_insert (by simpa), smul_mul', h, t.smul]
  simp only [emb, Op.turnEmb_apply, map_turn, ← this, Op.graph_smul]

theorem emb_of_le (o : On {x | owner x ∈ S} X) (l : S ⊆ T) : t.emb T X = t.emb S X := by
  rw [← Finset.union_eq_left.2 l]; clear l
  induction T using Finset.induction with
  | empty => simp
  | insert s T _ h =>
    rw [Finset.insert_union]
    by_cases m : s ∈ T ∪ S
    · rwa [Finset.insert_eq_of_mem m]
    simp only [emb, Op.turnEmb_apply] at h ⊢
    rw [t.prod_insert' m, turn_mul, turn_off (t.unit s) ⟨_, o, On.mono (t.on s) fun x e k => m (Finset.mem_union_right _ (e ▸ k))⟩, h]

def Merges (s : Site) (X : L.Sub ι) : Prop := On {x | owner x = s → x = plain s} (turn (t.θ s).graph X)

theorem exists_plain (n : Neutral X) (o : On {x | owner x ∈ S} X) (m : ∀ s ∈ S, t.Merges s X) :
    ∃ Y, Neutral Y ∧ ∀ᶠ T in atTop, along plain Y = t.emb T X := by
  have h (T) (l : T ⊆ S) : On {x | owner x ∈ S ∧ (owner x ∈ T → x = plain (owner x))} (t.emb S X) := by
    induction T using Finset.induction with
    | empty => simpa using t.mem (P := On {x | owner x ∈ S}) (fun s k => On.mono (t.on s) fun x e => show owner x ∈ S from e ▸ k) o
    | insert s T _ h =>
      obtain ⟨k, l⟩ := Finset.insert_subset_iff.1 l
      have := t.mem (S := S.erase s) (P := On {x | owner x = s → x = plain s})
        (fun a k => On.mono (t.on a) fun x e f => (Finset.ne_of_mem_erase k (e.symm.trans f)).elim) (m s k)
      rw [emb, Op.turnEmb_apply, ← turn_mul, ← t.prod_insert' (by simp), Finset.insert_erase k] at this
      exact On.mono (On.inter (h l) this) fun x p => ⟨p.1.1, fun e => (Finset.mem_insert.1 e).elim (fun e => e ▸ p.2 e) p.1.2⟩
  obtain ⟨g, e⟩ := Site.exists_extend S.countable_toSet plain.injective.injOn
  refine ⟨perm g⁻¹ (t.emb S X), (neutral_perm _).2 (t.mem (fun s _ => t.neutral s) n), (eventually_ge_atTop S).mono fun T l => ?_⟩
  rw [t.emb_of_le o l, along_eq (on_perm.2 (On.mono (h S le_rfl) fun x p => ?_)) e, perm_perm_inv]
  have : g⁻¹ x = owner x := Perm.inv_eq_iff_eq.2 ((p.2 p.1).trans (e _ p.1).symm)
  exact show g⁻¹ x ∈ (S : Set Site) from this ▸ p.1

end Turns

theorem exists_turns [HasCopies L] {I : Type} [Countable I] {σ : I → Type} [∀ i, Finite (σ i)] (X : ∀ i, L.Sub (σ i)) (s : I → Site) :
    ∃ t : Turns L, ∀ i, t.Merges (s i) (X i) := by
  obtain ⟨a⟩ : Nonempty Site := inferInstance
  let Y (i) := perm (blocks (swap a (s i)))⁻¹ (X i)
  obtain ⟨C, c, o⟩ := exists_on_family Y
  obtain ⟨Θ, n, off, p, m⟩ := RankTwoForms.exists_merge Y (R := C \ {x | owner x = a}) (c.mono fun _ h => h.1) (t := plain a) (by simp)
  obtain ⟨T, l, c', on⟩ := On.exists_countable off
  obtain ⟨k, fix, into⟩ := RankTwoForms.exists_perm_into (V := {x | owner x = a} \ insert (plain a) C) (c.insert (plain a)) c' (fun f =>
    Set.not_countable_univ (((f.countable.union (c.insert (plain a))).preimage (block a).injective).mono fun x _ => by simp; tauto))
    Set.disjoint_sdiff_right
  obtain ⟨θ, u, rfl⟩ := Op.exists_unit p
  have on : On {x | owner x = a} (k • θ).graph := Op.graph_smul (x := θ) k ▸ On.mono (On.image on k) fun y h => by
    obtain (e | e) | e := into h
    · simp [e]
    · obtain ⟨x, m, f⟩ := h
      obtain rfl := k.injective (f.trans (fix y (.inr e)).symm)
      by_contra n; exact l m ⟨e, n⟩
    · exact e.1
  refine ⟨⟨fun s => blocks (swap a s) • k • θ, fun s => ?_, fun s => by simpa using n, fun s => ?_, fun g s => Op.graph_inj.1 ?_⟩, fun i => ?_⟩
  · exact Op.isPacking_graph.1 (by simpa only [Op.graph_smul] using (p.hom (perm k).toHom).hom (perm _).toHom)
  · rw [Op.graph_smul, on_perm]
    exact On.mono on (cell.surjective.forall.2 fun ⟨_, _⟩ => by simp +contextual)
  · rw [← mul_smul, Op.graph_smul, Op.graph_smul (blocks _)]
    exact On.congr on (cell.surjective.forall.2 fun ⟨_, _⟩ => by simp +contextual)
  · have e : X i = perm (blocks (swap a (s i))) (perm k (Y i)) := by rw [On.fixed (o i) fun x h => fix x (.inr h), perm_perm_inv]
    rw [Turns.Merges, e]; simp only [Op.graph_smul, ← map_turn]
    rw [On.fixed (m i) fun x h => fix x (h.imp_right (·.1)), on_perm]
    exact On.mono (m i) (cell.surjective.forall.2 fun ⟨b, x⟩ => by simp [swap_apply_eq_iff]; tauto)

theorem value_id (A : Family V L) {n} (e : Term V n) : value id A e = e.eval A := by induction e <;> simp [*]

theorem exists_copy {L₀ : Lin} [World L₀] [HasCopies L] [∀ n, Countable (V n)] {u : Site × J ↪ Site} {A₀ : Family V L₀} {A : Family V L}
    (c : IsCopy u A₀ A) : ∃ B : Family V L, (∀ n i, Neutral (B n i)) ∧ A₀.type = B.type := by
  obtain ⟨a⟩ : Nonempty Site := inferInstance
  obtain ⟨v, hv⟩ : ∃ v : Site ↪ Site, ∀ p, v (u p) = cell (p.1, some (u (a, p.2))) := by
    let f := Function.extend u (fun p => (p.1, some (u (a, p.2)))) fun x => (a, some x)
    have e (p) : f (u p) = _ := u.injective.extend_apply ..
    have e' {x} (n : ¬∃ p, u p = x) : f x = _ := Function.extend_apply' _ _ _ n
    refine ⟨.trans ⟨f, fun x y h => ?_⟩ cell, fun p => congrArg cell (e p)⟩
    obtain ⟨p, rfl⟩ | m := em (∃ p, u p = x) <;> obtain ⟨q, rfl⟩ | n := em (∃ p, u p = y)
    · simpa [e, Prod.ext_iff] using h
    · rw [e, e' n] at h; exact (n ⟨_, Option.some.inj (congrArg (·.2) h)⟩).elim
    · rw [e, e' m] at h; exact (m ⟨_, Option.some.inj (congrArg (·.2) h.symm)⟩).elim
    · simpa [e' m, e' n] using h
  choose S on using c.on
  obtain ⟨t, m⟩ := exists_turns (I := Σ n i, S n i) (fun i => along v (A i.1 i.2.1)) (·.2.2)
  choose B neutral h using fun n i => t.exists_plain (S := S n i) (neutral_along (u := v) |>.2 (c.neutral n i))
    (on_along (on n i) (by rintro _ ⟨p, h, rfl⟩; simpa [hv] using h)) fun s k => m ⟨n, i, s, k⟩
  refine ⟨B, neutral, funext fun ⟨n, e⟩ => ?_⟩
  set b := fun g : Perm Site => Perm.viaEmbedding (g.prodCongr (.refl J)) u
  suffices On (.range u) (value b A e) ∧ ∀ᶠ T in atTop, along plain (e.eval B) = t.emb T (along v (value b A e)) by
    obtain ⟨T, k⟩ := this.2.exists
    simpa [Family.type, b, c.rk_eq, value_id] using congrArg rk k.symm
  induction e with
  | var i => exact ⟨On.mono (on _ i) (Set.image_subset_range ..), h _ i⟩
  | top => exact ⟨Class.top _, by simp⟩
  | inf _ _ h k => exact ⟨Class.inf _ h.1 k.1, by filter_upwards [h.2, k.2] with T h k; simp [h, k]⟩
  | map _ _ h => exact ⟨Class.map _ h.1, h.2.mono fun T h => by simp [h]⟩
  | comap _ _ h => exact ⟨Class.comap _ h.1, h.2.mono fun T h => by simp [h]⟩
  | copy g e h =>
    refine ⟨on_perm.2 (On.mono h.1 (by rintro _ ⟨p, rfl⟩; simp [b, Perm.viaEmbedding_apply])), ?_⟩
    filter_upwards [(tendsto_finset_image_atTop_atTop g.symm_apply_apply).eventually h.2] with T k
    have := congrArg (perm (blocks g) ·) k
    simp only [t.perm_emb, Finset.image_image, Equiv.self_comp_symm, Finset.image_id] at this
    refine .trans ?_ (this.trans (congrArg (t.emb T ·) (.symm ?_))) <;> simp only [Term.eval, value, perm_eq_along]
    · exact (along_along (w := g.toEmbedding.trans plain) (on_univ _) fun _ _ => rfl).trans (along_along (on_univ _) (by simp)).symm
    · refine (along_along (w := (b g).toEmbedding.trans v) h.1 fun _ _ => rfl).trans (along_along h.1 ?_).symm
      rintro _ ⟨p, rfl⟩; simp [b, hv, Perm.viaEmbedding_apply]

end LanglandsGroupTheory.Spectator
