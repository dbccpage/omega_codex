import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.GradedSubmoduleLattice
import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Quotient.SaturatedQuotient

noncomputable section
namespace SteinbergRankThree.Bundles.Pieces
open GaussianFoundations Maass RankTwoForms Lam Curves Function

variable [Datum] {K : Lin} [Tensor K] [ValuedField K] {M : Weights} {V ε : Type} [AddCommGroup V] [Module (Bop K)ᵐᵒᵖ V]
  {φ : M.S →+* Module.End (UnitBallSubring₆ K) V} {A B C : Pieces φ} {P : NefGradedModule M (UnitBallSubring₆ K)} {a b : M.nef} {δ : M.Vert} {n : ℕ}

theorem Exact.sup (h : A.Exact) (k : B.Exact) (i : (A ⊓ B).Exact) : (A ⊔ B).Exact := fun a μ _ s n x m z => by
  have c (i j) := (Commute.all (s i) (s j)).map φ
  have mem {A : Pieces φ} {x} (m : ∀ S : Finset _, x S ∈ A.obj (a + S.card • μ)) S : kos (fun c => φ (s c)) x S ∈ A.obj (a + S.card • μ) :=
    A.koszul_mod n a (fun S => ⟨_, m S⟩) S ▸ Subtype.prop _
  choose u p v q e using fun S => Submodule.mem_sup.1 (m S)
  obtain rfl : u + v = x := funext e
  obtain ⟨y, o, r⟩ := (h a μ s n).quot (i a μ s n) (fun _ _ => And.left) c p fun S =>
    ⟨mem p S, eq_neg_of_add_eq_zero_left ((kos_add ..).symm.trans z) ▸ neg_mem (mem q S)⟩
  obtain ⟨w, l, e⟩ := k a μ s n (u - kos _ y + v) (fun S => add_mem (r S).2 (q S)) (by rw [sub_add_eq_add_sub, kos_sub, z, kos_kos c, sub_zero])
  exact ⟨y + w, fun S => Submodule.add_mem_sup (o S) (l S), by rw [kos_add, e]; abel⟩

theorem Presents.quot (h : Presents P A B) (l : B ≤ A) (p : 0 ≤ δ) (w : b - a = M.wt δ) : Presents (P.quot a b) (A.shift b) (A.shift a ⊔ B.shift b) := by
  obtain ⟨π, s, z, e⟩ := h
  have o : 1 ∈ M.sec (b - a) := w ▸ M.one_mem_wt p
  refine ⟨fun c => ((P.lower a b).obj c).mkQ ∘ₗ π (b + c), fun _ => (Submodule.mkQ_surjective _).comp (s _),
    fun c x => (Submodule.Quotient.mk_eq_zero _).trans ?_, fun m x => (NefGradedModule.Sub.quot_act _ m _).trans (congrArg _ (e (by simpa using m) x))⟩
  simp only [NefGradedModule.lower, iSup_pos o, LinearMap.mem_range]
  refine ((s (a + c)).exists.trans (exists_congr fun y => by rw [e (by simpa), eq_comm, ← sub_eq_zero, ← map_sub, z])).trans ?_
  simp [Submodule.mem_sup, ← eq_sub_iff_add_eq']

theorem Presents.size_flat (h : Presents P A B) (l : B ≤ A) (f : A.Flat) (g : B.Flat) (k : P.Flat) (ρ : State M (UnitBallSubring₆ K) n) (p : 0 ≤ δ)
    (w : b - a = M.wt δ) : ρ.size (A.mod.quot a b) = ρ.size (B.mod.quot a b) + ρ.size (P.quot a b) := by
  have v (c : M.nef) : (b + c : M.nef) - (a + c : M.nef) = M.wt δ := by simpa
  have q := (presents_modulo (A.shift a ⊔ B.shift b) (A.shift a)).pull (A := B.shift b) (B := B.shift a) (f := .id) (fun _ _ _ _ => rfl)
    (by simp [sup_comm]) fun c => le_antisymm (fun x m => by
      obtain ⟨π, -, z, e⟩ := h
      refine (z _ ⟨x, m.2⟩).1 ((map_eq_zero_iff _ (k.injective p (v c))).1 ?_)
      rw [e (v c ▸ M.one_mem_wt p), z]; simpa using m.1) (le_inf (B.mono p (v c)) (l _))
  rw [← q.size_eq (B.presents_quot p w) (g.mod.good p w)]
  exact (presents_modulo ..).size_add (A.presents_quot p w) (h.quot l p w) (fun _ => le_sup_left) (fun c => sup_le (A.mono p (v c)) (l _)) ρ
    (q.good_of (B.presents_quot p w) (g.mod.good p w)) (f.mod.good p w) (k.good p w)

theorem Saturates.flat_sub (h : A.Saturates B) : B.Flat := ⟨h.exact, fun {a b _} p w => by
  have n := h.flat.near p w
  have l c : relLength (B.obj (b + c)) (B.obj (a + c)) ≤ _ := le_add_self.trans_eq (h.length_add p w c)
  exact ⟨fun c => ne_top_of_le_ne_top (n.finite c) (l c), fun c μ m o =>
    (n.grows c μ m o).imp fun _ e => e.mono fun _ => (ENNReal.toReal_mono (n.finite _) (l _)).trans⟩⟩

theorem Saturates.of_le (h : A.Saturates B) (k : A.Saturates C) (l : C ≤ B) : B.Saturates C :=
  ⟨h.flat_sub, k.exact, l, fun p w => (inf_le_inf_right _ (h.le _)).trans (k.inf_le p w)⟩

theorem Saturates.size_add (h : A.Saturates B) (ρ : State M (UnitBallSubring₆ K) n) (p : 0 ≤ δ) (w : b - a = M.wt δ) :
    ρ.size (A.mod.quot a b) = ρ.size (B.mod.quot a b) + ρ.size ((A.modulo B).quot a b) :=
  (presents_modulo A B).size_flat h.le h.flat h.flat_sub h.modulo ρ p w

theorem Saturates.size_sup (h : A.Saturates B) (k : A.Saturates C) (i : A.Saturates (B ⊓ C)) (s : A.Saturates (B ⊔ C)) (ρ : State M (UnitBallSubring₆ K) n) (p : 0 ≤ δ)
    (w : b - a = M.wt δ) : ρ.size ((B ⊔ C).mod.quot a b) + ρ.size ((B ⊓ C).mod.quot a b) = ρ.size (B.mod.quot a b) + ρ.size (C.mod.quot a b) := by
  have t := s.of_le k le_sup_right
  have := ((presents_modulo (B ⊔ C) C).pull (A := B) (B := B ⊓ C) (f := .id) (fun _ _ _ _ => rfl) (by simp) fun _ => rfl).size_flat
    inf_le_left h.flat_sub i.flat_sub t.modulo ρ p w
  linarith [t.size_add ρ p w]

theorem size_cube [DecidableEq ε] {N : Finset ε → Pieces φ} (f : A.Flat) (h : ∀ F, A.Saturates (N F))
    (d : ∀ F G e, Disjoint F G → e ∉ F → e ∉ G → (N (insert e F) ⊓ G.sup fun i => N (insert i F)) = G.sup fun i => N (insert i (insert e F)))
    (s : ∀ F G : Finset ε, Disjoint F G → ∀ {a b : M.nef} {δ}, 0 ≤ δ → b - a = M.wt δ →
      A.obj a ⊓ (G.sup fun i => N (insert i F)).obj b ≤ (G.sup fun i => N (insert i F)).obj a) {F G} (o : Disjoint F G) :
    A.Saturates (G.sup fun i => N (insert i F)) ∧ ∀ {n} (ρ : State M (UnitBallSubring₆ K) n) {a b : M.nef} {δ}, 0 ≤ δ → b - a = M.wt δ →
      ∑ E ∈ G.powerset, (-1) ^ E.card * ρ.size ((N (E ∪ F)).mod.quot a b) =
        ρ.size ((N F).mod.quot a b) - ρ.size ((G.sup fun i => N (insert i F)).mod.quot a b) := by
  induction G using Finset.induction generalizing F with
  | empty =>
    have z : A.Saturates ⊥ := ⟨f, fun _ _ _ _ _ x m _ => ⟨0, by simp, by rw [kos_zero]; exact (funext m).symm⟩, fun _ => bot_le, s F ∅ o⟩
    refine ⟨z, fun ρ _ _ _ p w => ?_⟩
    have q := presents_quot (⊥ : Pieces φ) p w
    have g := z.flat_sub.mod.good p w
    rw [Finset.powerset_empty, Finset.sum_singleton, Finset.empty_union, Finset.sup_empty, Finset.card_empty]
    linarith [q.size_add (B := ⊥) q q le_rfl le_rfl ρ g g g]
  | insert e G n ih =>
    rw [Finset.disjoint_insert_right] at o
    obtain ⟨u, x⟩ := ih o.2
    obtain ⟨v, y⟩ := ih (Finset.disjoint_insert_left.2 ⟨n, o.2⟩)
    replace s := @s F _ (Finset.disjoint_insert_right.2 o)
    rw [← d F G e o.2 o.1 n] at v y
    rw [Finset.sup_insert] at s ⊢
    have t : A.Saturates _ := ⟨f, (h _).exact.sup u.exact v.exact, sup_le (h _).le u.le, s⟩
    refine ⟨t, fun ρ a b _ p w => ?_⟩
    have r E (m : E ∈ G.powerset) : (insert e E).card = E.card + 1 := Finset.card_insert_of_notMem (Finset.notMem_of_mem_powerset_of_notMem m n)
    simp +contextual only [Finset.sum_powerset_insert n, r, Finset.insert_union_comm, pow_succ, mul_neg_one, neg_mul, Finset.sum_neg_distrib]
    linarith [x ρ p w, y ρ p w, (h _).size_sup u v t ρ p w]

end SteinbergRankThree.Bundles.Pieces
