import Gln.GaussianModel.RationalPoints.Scalars.Field
import Gln.GaussianModel.Foundations.Sites.Packing
import Gln.GaussianModel.Foundations.Sites.Words

noncomputable section
namespace GaussianFoundations.Points.Construction.Recording
open Finset Lin.Sub Function
open Lin.Map (toEnd)
variable {L : Lin} [World L] {ι κ α β V : Type} [Finite ι] [Finite κ] {S T : Set Site}

structure Reflects (S : Set Site) (r : α → L.Map Unit Unit) : Prop where
  lies (c) : (On S).HasMap (r c)
  mem_iff {κ : Type} [Finite κ] {X : L.Sub κ} : On Sᶜ X → ∀ x : κ → L.M, (∀ c, (fun k => toEnd (r c) (x k)) ∈ X) ↔ x ∈ X

namespace Reflects
variable {r : α → L.Map Unit Unit} {s : β → L.Map Unit Unit}

theorem mono (h : Reflects S r) (l : S ⊆ T) : Reflects T r :=
  ⟨fun c => On.mono (h.lies c) l, fun o => h.mem_iff (On.mono o (Set.compl_subset_compl.2 l))⟩

theorem comp (h : Reflects S r) {f : β → α} (s : Surjective f) : Reflects S fun b => r (f b) :=
  ⟨fun _ => h.lies _, fun o x => s.forall.symm.trans (h.mem_iff o x)⟩

theorem commute (h : Reflects S r) (k : Reflects T s) (d : Disjoint S T) (a b) : Commute (r a) (s b) :=
  Lin.Map.commute_of_indep (On.indep (h.lies a) (k.lies b) d)

theorem mul (h : Reflects S r) (k : Reflects S s) : Reflects S fun p : α × β => r p.1 * s p.2 :=
  ⟨fun _ => (h.lies _).comp (k.lies _), fun o x => by
    rw [← k.mem_iff o, Prod.forall, forall_comm]; exact forall_congr' fun b => h.mem_iff o fun k => toEnd (s b) (x k)⟩

theorem prod {r : V → α → L.Map Unit Unit} [Nonempty (V → α)] (h : ∀ v, Reflects S (r v)) (c : Pairwise fun v w => ∀ a b, Commute (r v a) (r w b))
    (s : Finset V) : Reflects S fun u : V → α => s.noncommProd (fun v => r v (u v)) fun _ _ _ _ n => c n _ _ := by
  classical
  refine ⟨fun u => Submonoid.noncommProd_mem ((On S).subring Unit).toSubmonoid _ _ _ fun v _ => (h v).lies _, fun {κ _ X} o => ?_⟩
  induction s using Finset.induction with
  | empty => exact fun x => ⟨fun m => m (Classical.arbitrary _), fun m _ => m⟩
  | insert v s n H =>
    intro x
    have e (u : V → α) (a) : (insert v s).noncommProd (fun w => r w (update u v a w)) (fun _ _ _ _ n => c n _ _) =
        s.noncommProd (fun w => r w (u w)) (fun _ _ _ _ n => c n _ _) * r v a := (noncommProd_insert_of_notMem' _ _ _ _ n).trans <|
      congrArg₂ _ (noncommProd_congr rfl (fun w m => by rw [update_of_ne (ne_of_mem_of_not_mem m n)]) _) (by simp)
    rw [← (h v).mem_iff o]
    refine ⟨fun m a => (H _).1 fun u => ?_, fun m u => ?_⟩
    · have := m (update u v a); rwa [e] at this
    · rw [← update_eq_self v u, e]; exact (H _).2 (m _) u

end Reflects

variable (L ι S) in
structure SubspacePacking where
  op : ι → L.Map Unit Unit
  base : L.Sub Unit
  reflects : Reflects S op
  lies : On S base
  rk_base : Nat.card ι * rk base = 1
  mem (c y) : op c y ∈ base

namespace SubspacePacking
variable (P : SubspacePacking L ι S) {X Y : L.Sub ι}

def map : L.Map Unit ι := (Lin.Map.ofMat (.pull (·, ()))).comp (.tuple P.op)

theorem map_apply (y) : P.map y = fun c => P.op c y () := by simp [map]

theorem on_map : (On S).HasMap P.map := .comp (.ofMat _) (.tuple P.reflects.lies)

def pack (X : L.Sub ι) : L.Sub Unit := P.map.preimage X

theorem mem_pack {y} : y ∈ P.pack X ↔ (fun c => P.op c y ()) ∈ X := by simp [pack, map_apply]

theorem on_pack (l : S ⊆ T) (o : On T X) : On T (P.pack X) := Class.HasMap.preimage (On.mono P.on_map l) o

theorem pack_pow {B : L.Sub Unit} (o : On Sᶜ B) : P.pack (B.pow ι) = B := by
  ext y; rw [mem_pack, Lin.Sub.mem_pow]; exact P.reflects.mem_iff o y

@[simp] theorem pack_top : P.pack ⊤ = ⊤ := by simp [pack]
@[simp] theorem pack_bot : P.pack ⊥ = ⊥ := by simpa using P.pack_pow (On _).bot
theorem pack_inf : P.pack (X ⊓ Y) = P.pack X ⊓ P.pack Y := Lin.Map.preimage_inf ..
theorem pack_mono (l : X ≤ Y) : P.pack X ≤ P.pack Y := P.map.preimage_mono l
theorem injective : Injective P.map := P.map.injective_iff.2 P.pack_bot

theorem rk_pack (o : On Sᶜ X) : Nat.card ι * rk (P.pack X) = rk X := by
  have e : P.map.range = P.base.pow ι := eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 fun y _ => by simpa [map_apply] using (P.mem · y))
    (by simp [P.rk_base, P.map.rk_image_eq _ P.injective])
  rw [← P.map.rk_image_eq _ P.injective, pack, Lin.Map.image_preimage, e, inf_comm, rk_inf_pow (On.indep_compl P.lies o).symm,
    mul_left_comm, P.rk_base, mul_one]

include P in
theorem one_le : (1 : ℝ) ≤ Nat.card ι := Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun e => by simpa [e] using P.rk_base)

theorem pack_sup (x : On Sᶜ X) (y : On Sᶜ Y) : P.pack (X ⊔ Y) = P.pack X ⊔ P.pack Y := by
  refine (eq_of_le_of_rk_le (sup_le (P.pack_mono le_sup_left) (P.pack_mono le_sup_right)) (le_of_mul_le_mul_left ?_ (one_pos.trans_le P.one_le))).symm
  rw [eq_sub_of_add_eq (rk_sup_add_inf (P.pack X) _), ← pack_inf]
  linarith [P.rk_pack x, P.rk_pack y, P.rk_pack ((On _).inf x y), P.rk_pack ((On _).sup x y), rk_sup_add_inf X Y]

variable (L ι) in
theorem nonempty [Nonempty ι] (u : S.Infinite) : Nonempty (SubspacePacking L ι S) := by
  obtain ⟨Φ, h, o⟩ : ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ On S Φ := by
    obtain ⟨Φ, h, -⟩ := World.exists_packing (L := L) ι
    obtain ⟨T, c, o⟩ := exists_on Φ
    obtain ⟨f, i⟩ := Set.countable_iff_exists_injOn.1 c
    obtain ⟨g, e⟩ := Site.exists_extend c ((Subtype.val_injective.comp u.natEmbedding.injective).comp_injOn i)
    exact ⟨_, h.perm g, On.mono (On.image o g) (Set.image_subset_iff.2 fun s m => by simp [e s m])⟩
  choose e m using h.packs.target
  have r (y x) : Φ.relSymm.Rel y x ↔ e y = x := by
    rw [rel_relSymm]; exact ⟨fun k => (h.packs.eq_iff (m y) k).2 rfl, fun k => k ▸ m y⟩
  let E : L.Map Unit ι := ⟨e, _, r⟩
  have oE : (On S).HasMap E := by
    rw [Class.HasMap, show E.graph = Φ.relSymm from rel_ext fun y x => Lin.Map.rel_graph.trans (r y x).symm]; exact (On S).comap o
  refine ⟨fun c => (Lin.Map.ofMat (.pull fun _ => c)).comp E, packBase Φ, ⟨fun c => .comp (.ofMat _) oE, fun {κ _ X} x y => ?_⟩,
    (On S).packBase o, by simp [h.rk_base, Nat.card_pos.ne'], fun c y => ?_⟩
  · conv_rhs => rw [← h.pack_left (On.indep_compl o x).symm,
      (h.along κ).mem_pack_iff (x := fun p => E (fun _ => y p.1) p.2) (mem_packAlong.2 fun k => m fun _ => y k)]
    simp [Lin.Map.toEnd_apply]
  · simpa using Lin.Sub.mem_pow.1 ((h.packs.source (E y)).1 ⟨y, m y⟩) c

variable [Finite α] [Finite β]

def prod (P : SubspacePacking L α S) (Q : SubspacePacking L β T) (d : Disjoint S T) : SubspacePacking L (α × β) (S ∪ T) where
  op p := P.op p.1 * Q.op p.2
  base := P.base ⊓ Q.base
  reflects := (P.reflects.mono (by simp)).mul (Q.reflects.mono (by simp))
  lies := (On _).inf (On.inl P.lies) (On.inr Q.lies)
  rk_base := by rw [(On.indep P.lies Q.lies d).rk_inf, Nat.card_prod, Nat.cast_mul, mul_mul_mul_comm, P.rk_base, Q.rk_base, mul_one]
  mem p y := ⟨P.mem .., by rw [P.reflects.commute Q.reflects d]; exact Q.mem ..⟩

theorem exists_pi [Fintype V] [DecidableEq V] [Nonempty (V → α)] {U : V → Set Site} (P : ∀ v, SubspacePacking L α (U v))
    (d : Pairwise fun v w => Disjoint (U v) (U w)) : ∃ Q : SubspacePacking L (V → α) (⋃ v, U v),
      ∀ v, ∃ r, Reflects (⋃ v, U v) r ∧ ∀ u a, Q.op (update u v a) = r u * (P v).op a := by
  have c : Pairwise fun v w => ∀ a b, Commute ((P v).op a) ((P w).op b) := fun v w n => (P v).reflects.commute (P w).reflects (d n)
  have r := Reflects.prod (fun v => (P v).reflects.mono (Set.subset_iUnion U v)) c
  refine ⟨⟨_, univ.inf fun v => (P v).base, r univ, (On _).finsetInf fun v _ => On.mono (P v).lies (Set.subset_iUnion U v), ?_,
    fun u y => mem_finsetInf.2 fun v m => ?_⟩, fun v => ⟨_, r (univ.erase v), fun u a => ?_⟩⟩
  · rw [rk_finsetInf_indep fun v _ w _ n => On.indep (P v).lies (P w).lies (d n), Nat.card_pi, Nat.cast_prod, ← prod_mul_distrib]
    simp [rk_base]
  · exact congr($(mul_noncommProd_erase univ m (fun v => (P v).op (u v)) fun _ _ _ _ n => c n _ _) y ∈ _).mp ((P v).mem ..)
  · exact (noncommProd_erase_mul _ (mem_univ v) (fun w => (P w).op (update u v a w)) fun _ _ _ _ n => c n _ _).symm.trans <|
      congrArg₂ _ (noncommProd_congr rfl (fun w m => by rw [update_of_ne (ne_of_mem_erase m)]) _) (by simp)

theorem exists_positions [Fintype V] [DecidableEq V] [Nonempty ι] (e : (V → α) × (V → β) ≃ ι) {A B : V → Set Site}
    (l : ∀ i, SubspacePacking L α (A i)) (r : ∀ j, SubspacePacking L β (B j)) (dA : Pairwise fun v w => Disjoint (A v) (A w))
    (dB : Pairwise fun v w => Disjoint (B v) (B w)) (d : ∀ i j, Disjoint (A i) (B j)) (a : ∀ i, A i ⊆ S) (b : ∀ j, B j ⊆ S) :
    ∃ P : SubspacePacking L ι S, ∀ i j {Z : L.Sub (α × β)}, On Sᶜ Z → ∀ y,
      (∀ u v, (fun p : α × β => P.op (e (update u i p.1, update v j p.2)) y ()) ∈ Z) ↔ y ∈ ((l i).prod (r j) (d i j)).pack Z := by
  obtain ⟨_, _⟩ := nonempty_prod.1 e.nonempty
  obtain ⟨P, hP⟩ := exists_pi l dA
  obtain ⟨Q, hQ⟩ := exists_pi r dB
  replace a := Set.iUnion_subset a
  replace b := Set.iUnion_subset b
  let M := P.prod Q (by simp [d])
  refine ⟨⟨fun c => M.op (e.symm c), M.base, (M.reflects.comp e.symm.surjective).mono (Set.union_subset a b), On.mono M.lies (Set.union_subset a b),
    Nat.card_congr e ▸ M.rk_base, fun _ => M.mem _⟩, fun i j Z o y => ?_⟩
  obtain ⟨p, hp, ep⟩ := hP i
  obtain ⟨q, hq, eq⟩ := hQ j
  rw [mem_pack, ← ((hp.mono a).mul (hq.mono b)).mem_iff o, Prod.forall]
  simp only [M, prod, e.symm_apply_apply, ep, eq, fun a v => ((l i).reflects.commute hq (by simp [d]) a v).mul_mul_mul_comm]
  rfl

end SubspacePacking
end GaussianFoundations.Points.Construction.Recording
