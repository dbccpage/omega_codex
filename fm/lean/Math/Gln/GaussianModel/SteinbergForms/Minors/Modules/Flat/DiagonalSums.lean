import Gln.GaussianModel.SteinbergForms.Cycles.Basic
import Gln.GaussianModel.SteinbergForms.Variety.Stars.SubspaceJetBound
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.BranchesRoots
import Gln.GaussianModel.SteinbergRankThree.Labels.Approximate.Copies
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section
namespace SteinbergForms.Minors.Modules
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
export SteinbergRankThree.Picard.Modules (image_le_of_off image_inf_le image_finsetInf_le image_finsetSup_le excess_finsetInf)

section
variable {α : Type*} [Lattice α] [OrderBot α] [RankLattice α] {a n : α}

theorem excess_sub_excess_sup (a b c : α) : exc a b - exc a (b ⊔ c) = exc (a ⊓ (b ⊔ c)) b := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_of_le_right (le_sup_left (a := b))]; ring

theorem excess_add_excess₂ (a b c : α) : exc a (b ⊔ c) + exc b c = exc (a ⊔ b) c := by simp [exc, sup_assoc]

theorem excess_le_add_inf₂ (l : a ≤ n) (b c : α) : exc a c ≤ exc a b + exc (n ⊓ b) c :=
  (excess_triangle₄ a (n ⊓ b) c).trans_eq (by rw [excess_eq_rank_sub_rank_inf₂ a, excess_eq_rank_sub_rank_inf₂ a, ← inf_assoc, inf_of_le_left l])

theorem excess_finsetSup_le₄ {I : Type*} (s : Finset I) (a : I → α) (b) : exc (s.sup a) b ≤ ∑ i ∈ s, exc (a i) b := by
  induction s using cons_induction with
  | empty => simp [exc]
  | cons i s n h => grw [sup_cons, sum_cons, excess_sup_le₂, h]

end

variable {Ω : Lin} [Tensor Ω] {G : DimGroup} {P ι I : Type} [MulAction G P] [Fintype ι] {X Y N A B : Ω.Sub Unit} {R Q : Set Site} {ε : ℝ}

theorem excess_inf_sup_eq_mul₆ (x : On R X) (a : On R A) (y : On Q Y) (b : On Q B) (d : Disjoint R Q) : exc (X ⊓ Y) (A ⊔ B) = exc X A * exc Y B := by
  simpa using excess_finsetInf (s := {true, false}) (X := (cond · X Y)) (Y := (cond · A B)) (R := (cond · R Q)) (pairwise_disjoint_on_bool.2 d) (by simp [*])

structure Room (R Q H : Set Site) : Prop where
  countable : H.Countable
  subset : Q ⊆ H
  off : Disjoint R H
  infinite : (H \ Q).Infinite

theorem exists_rooms {Q : ι → Set Site} (c : R.Countable) (q : ∀ i, (Q i).Countable) (d : Pairwise fun i j => Disjoint (Q i) (Q j))
    (off : ∀ i, Disjoint R (Q i)) : ∃ H : ι → Set Site, Pairwise (fun i j => Disjoint (H i) (H j)) ∧ ∀ i, Room R (Q i) (H i) := by
  have k : (R ∪ ⋃ i, Q i)ᶜ.Infinite := fun f => Set.not_countable_univ (Set.union_compl_self _ ▸ (c.union (Set.countable_iUnion q)).union f.countable)
  obtain ⟨e, inj⟩ := exists_injective_nat (ι × ℕ)
  obtain ⟨f, inj, m⟩ : ∃ f : ι × ℕ → Site, f.Injective ∧ ∀ p, f p ∉ R ∪ ⋃ i, Q i :=
    ⟨_, Subtype.val_injective.comp (k.natEmbedding.injective.comp inj), fun _ => (k.natEmbedding _ _).2⟩
  simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at m
  refine ⟨fun i => Q i ∪ .range (f ⟨i, ·⟩), fun i j n => ?_, fun i => ⟨(q i).union (Set.countable_range _), by simp,
    (off i).union_right (by simp [Set.disjoint_right, m]),
      Set.infinite_of_injective_forall_mem (inj.comp (Prod.mk_right_injective i)) (by simp [m])⟩⟩
  exact .union_left ((d n).union_right (by simp [Set.disjoint_right, m])) (by simp [Set.disjoint_left, m, inj.eq_iff, n.symm])

theorem Room.exists_perm {H U} (h : Room R Q H) (c : R.Countable) (u : U.Countable) (d : Disjoint R U) :
    ∃ g : Equiv.Perm Site, (∀ s ∈ R ∪ Q, g s = s) ∧ g '' U ⊆ H := by
  obtain ⟨g, f, l⟩ := SteinbergRankThree.Near.exists_perm_into (T := H) (c.union (h.countable.mono h.subset)) u (h.infinite.mono (by have := h.off; tauto_set))
  refine ⟨g, f, Set.image_subset_iff.2 fun s m => (l ⟨s, m, rfl⟩).elim (Or.rec (fun r => ?_) (h.subset ·)) id⟩
  exact (d.notMem_of_mem_left (g.injective (f _ (.inl r)) ▸ r) m).elim

variable (Ω ι) in
structure Factors where
  space : ι → Ω.Sub Unit
  sites : ι → Set Site
  on (i) : On (sites i) (space i)
  disjoint : Pairwise fun i j => Disjoint (sites i) (sites j)

def factors (T : Tuple Ω G P ι) : Factors Ω ι := ⟨_, _, fun i => (T.frame i).on_space, T.disjoint⟩

inductive Plain (T : Factors Ω ι) : Ω.Sub Unit → Prop
  | of {X : Ω.Sub Unit} : (∀ i, X ≤ (T.space i) ∨ On (T.sites i)ᶜ X) → Plain T X
  | sup {X Y : Ω.Sub Unit} : Plain T X → Plain T Y → Plain T (X ⊔ Y)

def Cuts (T : Factors Ω ι) (N : Ω.Sub Unit) : Prop := ∀ ⦃X⦄, Plain T X → Plain T (N ⊓ X) ∧ ∀ ⦃Y⦄, Plain T Y → N ⊓ (X ⊔ Y) = N ⊓ X ⊔ N ⊓ Y

variable {T : Factors Ω ι} {s : Finset I} {Z : I → Ω.Sub Unit}

theorem Plain.off (h : On R X) (d : ∀ i, Disjoint R (T.sites i)) : Plain T X := .of fun i => .inr (On.mono h (d i).subset_compl_right)
theorem Plain.finsetSup (h : ∀ i ∈ s, Plain T (Z i)) : Plain T (s.sup Z) := sup_induction (.of fun _ => .inl bot_le) (fun _ a _ => a.sup) h

theorem Plain.split (h : Plain T X) (i) : ∃ A ≤ (T.space i), ∃ B, On (T.sites i)ᶜ B ∧ B ⊔ A = X := by
  induction h with
  | of h => exact (h i).elim (⟨_, ·, ⊥, Class.bot _, by simp⟩) (⟨⊥, bot_le, _, ·, by simp⟩)
  | sup _ _ h k =>
    obtain ⟨A, a, B, b, rfl⟩ := h; obtain ⟨A', a', B', b', rfl⟩ := k
    exact ⟨_, sup_le a a', _, Class.sup _ b b', sup_sup_sup_comm ..⟩

namespace Cuts

theorem frame (T : Factors Ω ι) (i) : Cuts T (T.space i) := by
  have k ⦃X⦄ (x : Plain T X) ⦃Y⦄ (y : Plain T Y) : (T.space i) ⊓ (X ⊔ Y) = (T.space i) ⊓ X ⊔ (T.space i) ⊓ Y := by
    obtain ⟨A, a, B, b, rfl⟩ := x.split i; obtain ⟨A', a', B', b', rfl⟩ := y.split i
    rw [sup_sup_sup_comm, ← inf_sup_assoc_of_le _ (sup_le a a'), ← inf_sup_assoc_of_le _ a, ← inf_sup_assoc_of_le _ a',
      (On.indep_compl (T.on i) b).inf_sup (On.indep_compl (T.on i) b'), sup_sup_sup_comm]
  refine fun X x => ⟨?_, k x⟩
  induction x with
  | of h =>
    refine .of fun j => ?_
    obtain rfl | n := eq_or_ne i j
    exacts [.inl inf_le_left, (h j).imp inf_le_of_right_le (Class.inf _ (On.mono (T.on i) (T.disjoint n).subset_compl_right))]
  | sup x y a b => exact k x y ▸ a.sup b

theorem inf (a : Cuts T A) (b : Cuts T B) : Cuts T (A ⊓ B) := fun _ x => by
  simp only [inf_assoc]; exact ⟨(a (b x).1).1, fun _ y => by rw [(b x).2 y, (a (b x).1).2 (b y).1]⟩

theorem finsetInf (h : ∀ i ∈ s, Cuts T (Z i)) : Cuts T (s.inf Z) := inf_induction (fun _ x => by simpa) (fun _ a _ => a.inf) h

theorem excess_inf_sup_le (c : Cuts T N) (x : Plain T X) (y : Plain T Y) (A) : exc (N ⊓ (X ⊔ Y)) A ≤ exc (N ⊓ X) A + exc (N ⊓ Y) A :=
  (c x).2 y ▸ excess_sup_le₂ ..

theorem excess_inf_finsetSup_le (c : Cuts T N) (h : ∀ i, Plain T (Z i)) (A) : exc (N ⊓ s.sup Z) A ≤ ∑ i ∈ s, exc (N ⊓ Z i) A := by
  induction s using cons_induction with
  | empty => simp [exc]
  | cons i s n k => grw [sup_cons, sum_cons, c.excess_inf_sup_le (h i) (.finsetSup fun i _ => h i), k]

theorem exc_inf_sup_le_add_sum (c : Cuts T N) (b : Plain T B) (h : ∀ i, Plain T (Z i)) (x : Plain T X) (l : X ≤ A) :
    exc (N ⊓ (B ⊔ s.sup Z ⊔ X)) A ≤ exc (N ⊓ B) A + ∑ i ∈ s, exc (N ⊓ Z i) A := by
  have k := Plain.finsetSup (s := s) fun i _ => h i
  grw [c.excess_inf_sup_le (b.sup k) x, c.excess_inf_sup_le b k, c.excess_inf_finsetSup_le h, excess_eq_zero₂.2 (inf_le_of_right_le l), add_zero]

end Cuts

variable [Complete Ω] {T : Tuple Ω G P ι}

def hang (T Z : Tuple Ω G P ι) (ψ : ι → Cell G) : Ω.Sub Unit := univ.sup fun i => (T.frame i).D (Z.frame i) (ψ i)

theorem le_hang (T Z : Tuple Ω G P ι) (ψ : ι → Cell G) (i) : (T.frame i).D (Z.frame i) (ψ i) ≤ hang T Z ψ :=
  le_sup (f := fun i => (T.frame i).D (Z.frame i) (ψ i)) (mem_univ i)

theorem on_D {T Z : Frame Ω G P} {ψ} (t : T.sites ⊆ R) (z : Z.sites ⊆ R) : On R (T.D Z ψ) := On.mono (T.on_D Z ψ) (Set.union_subset t z)

theorem on_hang {Z : Tuple Ω G P ι} {ψ} (t : T.sites ⊆ R) (z : Z.sites ⊆ R) : On R (hang T Z ψ) :=
  Class.finsetSup _ fun i _ => on_D ((T.subset_sites i).trans t) ((Z.subset_sites i).trans z)

theorem hang_star (T Z : Tuple Ω G P ι) (ψ : ι → Cell G) : hang Z T (ψ · |>.star) = hang T Z ψ := by simp [hang]

theorem Plain.D {A B : Frame Ω G P} (a : A ∈ Set.range T.frame ∨ Disjoint A.sites T.sites) (b : B ∈ Set.range T.frame ∨ Disjoint B.sites T.sites) (ψ) :
    Plain (factors T) (A.D B ψ) := .of fun i => by
  have k {A : Frame Ω G P} : A ∈ Set.range T.frame ∨ Disjoint A.sites T.sites → A = T.frame i ∨ A.sites ⊆ (T.frame i).sitesᶜ := by
    rintro (⟨j, rfl⟩ | d)
    exacts [(eq_or_ne j i).imp (congrArg _) (T.disjoint · |>.subset_compl_right), .inr (d.mono_right (T.subset_sites i)).subset_compl_right]
  obtain rfl | a := k a
  · exact .inl (Frame.D_le_left ..)
  obtain rfl | b := k b
  exacts [.inl (Frame.D_le_right ..), .inr (on_D a b)]

theorem image_box_le {f : Ω.Map Unit Unit} {T T' Z : Frame Ω G P} (o : On Z.sitesᶜ f.graph) (c : On (T.sites ∪ Z.sites)ᶜ N)
    (l : f.image (N ⊓ T.space) ≤ T'.space) (x A B) :
    exc (f.image (N ⊓ Z.box T x A B)) (Z.box T' x A B) ≤ exc (f.image (N ⊓ T.K x B)) (T'.K x B) := by
  have z {X : Ω.Sub Unit} (x : On Z.sites X) := image_le_of_off o x disjoint_compl_left
  rw [Frame.box, Indep.inf_sup (by sites [Z.on_K x A, T.on_space]) (by sites [T.on_K x B, Z.on_space]), Lin.Map.image_sup, inf_left_comm, inf_left_comm N]
  grw [Frame.box, excess_sup_sup, excess_eq_zero₂.2 (image_inf_le (z (Z.on_K ..)) l), zero_add]
  exact (excess_mono₃ (image_inf_le (z Z.on_space) le_rfl) le_rfl).trans ((excess_inf_inf ..).trans (by simp))

theorem exists_small_boxes {T Z : Frame Ω G P} (d : Disjoint Z.sites T.sites) (ψ : Cell G) {V} (v : V ∈ 𝓝 1) (e : 0 < ε) :
    ∃ s : Finset {p : P × Cell G × Cell G // InGraphs ψ p.2.1 p.2.2 ∧ p.2.2.supp ⊆ V ∧ p.2.2.peak ≤ ψ.peak},
      exc (Z.space ⊓ T.space ⊓ s.inf fun p => Z.box T p.1.1 p.1.2.1 p.1.2.2) (Z.D T ψ) ≤ ε := by
  let b (p : {p : P × Cell G × Cell G // InGraphs ψ p.2.1 p.2.2 ∧ p.2.2.supp ⊆ V ∧ p.2.2.peak ≤ ψ.peak}) := Z.box T p.1.1 p.1.2.1 p.1.2.2
  have le : Z.space ⊓ T.space ⊓ ⨅ p, b p ≤ Z.D T ψ := Frame.le_D.2 ⟨inf_le_left, fun x A B i => by
    obtain rfl | ⟨u, a, m⟩ := (eq_or_ne A 0).imp_right Cell.ne_zero.1
    · exact inf_le_left.trans (Frame.box_zero_left ..).ge
    have l : B.peak ≤ ψ.peak := Cell.peak_le ψ.peak_nonneg fun _ _ k => (le_add_of_nonneg_left (Cell.pos m).le).trans (Cell.le_peak (i _ _ _ _ m k))
    obtain ⟨n, φ, g, h, rfl⟩ := B.exists_sup_about v
    refine sup_induction (p := (_ ≤ Z.box T x A ·)) (inf_le_left.trans (Frame.box_zero_right ..).ge)
      (fun _ a _ b => Frame.box_sup_right d .. ▸ le_inf a b) fun j m => inf_le_of_right_le <|
        (iInf_le b ⟨(g j • x, A.about (g j)⁻¹, φ j), ?_, (h j).1, (h j).2.trans l⟩).trans (by simp [b, Frame.box_smul, Cell.about_about])
    simpa [Cell.about_about] using (i.mono le_rfl le_rfl (le_sup m)).about (g j)⁻¹⟩
  exact ((Continuous.tendsto' (f := fun X => exc (Z.space ⊓ T.space ⊓ X) (Z.D T ψ)) (by fun_prop) _ _ (excess_eq_zero₂.2 le)).comp
    (tendsto_finsetInf b)).eventually (ge_mem_nhds e) |>.exists

end SteinbergForms.Minors.Modules
