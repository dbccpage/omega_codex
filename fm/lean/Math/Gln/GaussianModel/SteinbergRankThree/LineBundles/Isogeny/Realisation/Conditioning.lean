import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Realisation.ConditioningEmbedding
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Realisation.HilbertPolynomials
noncomputable section
namespace SteinbergRankThree.Isogeny.World
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Motives.Split Function Filter Equiv
open Maass.HardSubspace₂.Charges (Consts block blocks exists_link_hom)
open GaussianFoundations.TestsBoundedBy (move)
variable {L L' : Lin} {t : ℚ} {R R' : Type} [Ring R] [Ring R']

structure Shared (L : Lin) [Ranked L] (t : ℚ) where
  (param i : Op L)
  x : ℕ → Slot → Op L
  param_mul : param * t.den = t.num
  areCopies {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ↪ ℕ) : AreCopies param i fun j => coeffs (x (e j))

def Shared.ops [Ranked L] (S : Shared L t) (N : Set ℕ) : Set (Op L) := {a | a = S.param ∨ a = S.i ∨ ∃ n ∈ N, ∃ v, a = S.x n v}

instance (k : ℕ) : Countable (Pencil (Fin k)) := Injective.countable (f := fun p : Pencil _ => (p.1, p.2, p.3, p.4)) (by rintro ⟨⟩ ⟨⟩; simp)

structure Test where
  (k m N : ℕ)
  p : Fin m → Pencil (Fin k)
  (r c : Fin (N + 1) → (Fin m → Fin 2) × (Fin k →₀ ℕ))
  deriving Countable

@[irreducible] def place : ℕ × ℕ ↪ Site := Nat.pairEquiv.toEmbedding.trans (Infinite.natEmbedding _)

namespace Test
variable (T : Test)

def mat (i : R) (x : Fin T.k → Slot → R) := minor (pencils i (fun j => coeffs (x j)) T.p) T.r T.c

theorem mat_map (f : R →+* R') (i x) : (T.mat i x).map f = T.mat (f i) fun j v => f (x j v) := minor_map ..

theorem mat_mem (B : Subring R) {i x} (h : i ∈ B) (k : ∀ j v, x j v ∈ B) (a b) : T.mat i x a b ∈ B :=
  congr($(T.mat_map B.subtype ⟨i, h⟩ fun j v => ⟨_, k j v⟩) a b ∈ B).mp (Subtype.prop _)

theorem fits {a} (l : ∀ y, (T.c y).2 ≤ a) (i : R) (x) : Fits i (fun j => coeffs (x j)) (T.mat i x) (hilbert T.p a) := ⟨_, T.p, a, T.r, T.c, l, rfl, rfl⟩

def power (n : ℕ) (i : R) (x : Site → Slot → R) := kron fun j : Fin n => T.mat i fun a => x (place (j, a))

theorem power_map (f : R →+* R') (n i x) : (T.power n i x).map f = T.power n (f i) fun j v => f (x j v) := by simp only [power, kron_map, mat_map]

theorem eventually_matrixRank_power_le_hilbert_pow [Ranked L] (S : Shared L t) {a} (l : ∀ y, (T.c y).2 ≤ a) (n) : ∀ᶠ p in apart, marking₂ (T.power n S.i fun s => S.x (p s)) ≤ hilbert T.p a ^ n :=
  (eventually_injOn (Finset.univ.image fun q : Fin n × Fin T.k => place (q.1, q.2))).mono fun p h => by
    have c := S.areCopies ⟨fun q : Fin n × Fin T.k => p (place (q.1, q.2)), fun a b e => by
      simpa [Prod.ext_iff, Fin.ext_iff] using h (Finset.mem_image_of_mem _ (Finset.mem_univ a)) (Finset.mem_image_of_mem _ (Finset.mem_univ b)) e⟩
    refine Fits.matrixRank_le_of_fits_of_areCopies (k := c) (.kron (.refl _) fun _ => ?_)
    simp only [Embedding.coeFn_mk, Embedding.refl_apply]; exact T.fits l ..

theorem matrixRank_power_eq_pow [Tensor L] {i : Op L} {x : Site → Slot → Op L} (o : On ∅ i.graph) (p : ∀ s v, On {s} (x s v).graph)
    (h : ∀ (g : Perm Site) s v, g • x s v = x (g s) v) (e : Fin T.k ↪ Site) (n) : marking₂ (T.power n i x) = marking₂ (T.mat i fun a => x (e a)) ^ n := by
  rw [power, matrixRank_kronecker_eq_prod (T := fun j : Fin n => .range fun a => place (j, a)) (fun _ _ n => by simp [onFun, Set.disjoint_left, Fin.val_inj, n.symm]), ← Fin.prod_const]
  · refine Finset.prod_congr rfl fun j _ => ?_
    obtain ⟨g, k⟩ := Perm.exists_extending_pair e (fun a => place (j, a)) e.injective fun _ _ => by simp [Fin.val_inj]
    rw [eq_comm, ← matrixRank_map _ (perm g), mat_map]; congr 2
    exacts [Op.graph_inj.1 ((Op.graph_smul g).trans (On.fixed o (by simp))), funext₂ fun a v => k a ▸ h g _ v]
  · exact fun j a b => mem_opsIn.1 (T.mat_mem _ (mem_opsIn.2 (On.mono o (by simp))) (fun _ _ => mem_opsIn.2 (On.mono (p ..) (by simp))) a b)

end Test

variable [World L] [World L'] (S : Shared L t)

variable (L) in
theorem exists_areUnits (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] : ∃ U : α → α → Consts L, AreUnits U :=
  let ⟨U, n, one, mul, _⟩ := exists_units L α
  ⟨fun a b => ⟨U a b, size_zero.1 (n a b)⟩, Subtype.ext (by simpa), fun _ _ _ _ => Subtype.ext ((mul ..).trans (by split <;> rfl))⟩

def gen (N : Set ℕ) : Set (End L) := {a | On {s | (blocks.symm s).1 ∈ Nat.succ '' N} a.graph} ∪ asEnd '' S.ops N

def copy : End L →+* Placement → End L := RingHom.pi fun p => (move (block (p (place 0) + 1))).onEnd Unit

theorem lies_copy (a : End L) : Motives.Split.Lies (gen S) {place 0} (copy a) := by
  refine ⟨.of_forall fun p => .inl ?_, fun h => by simp [copy, h]⟩
  have := on_move (block (p (place 0) + 1)) a.graph
  rw [Hom.map_graph] at this
  exact On.mono this (Set.range_subset_iff.2 fun s => ⟨p (place 0), by simp, congr($(blocks.symm_apply_apply (_, s)).1).symm⟩)

def test (T : Test) (n : ℕ) (p : Placement) : End L :=
  packed (fun a b => copy ((exists_areUnits L _).choose a b).1 p) (T.power n (asEnd S.i) fun s v => asEnd (S.x (p s) v))

variable (mem : ∀ {N}, ∀ a ∈ S.ops N, Neutral a.graph ∧ On {s | (blocks.symm s).1 = 0} a.graph)
include mem

theorem nonempty_over (H : Transfer (gen S) (.range (test S)) L') : Nonempty (Over (Neutral : Class L') t) := by
  have sub {a b : Placement → End L} : (∃ f, H.To a f) → (∃ f, H.To b f) → ∃ f, H.To (a - b) f := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, H.sub h k⟩
  obtain ⟨A, hA⟩ : ∃ A : Subring (Placement → End L), ∀ {a}, a ∈ A ↔ ∃ f, H.To a f :=
    ⟨{ AddSubgroup.ofSub {a | ∃ f, H.To a f} ⟨_, _, H.one⟩ fun _ h _ k => sub_eq_add_neg (G := Placement → End L) .. ▸ sub h k with
      one_mem' := ⟨_, H.one⟩, mul_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, H.mul h k⟩ }, .rfl⟩
  obtain ⟨ρ, link⟩ : ∃ ρ : A →+* Op L', ∀ a : A, H.To a (asEnd (ρ a)) :=
    let ⟨ρ, h⟩ := exists_link_hom H.toLink A.subtype fun a => hA.1 a.2; ⟨asEnd.symm.toRingHom.comp ρ, fun a => by simpa using h a⟩
  obtain ⟨ev, he⟩ : ∃ ev : Placement → A →+* Op L, ∀ p a, asEnd (ev p a) = a.1 p :=
    ⟨fun p => asEnd.symm.toRingHom.comp ((Pi.evalRingHom _ p).comp A.subtype), by simp⟩
  have size {N a} (m : a ∈ S.ops N) : Size (asEnd a) 0 := size_zero.2 (mem_opsIn.2 (mem a m).1)
  have lift {I} {a : Placement → Op L} (l : Motives.Split.Lies (gen S) I fun p => asEnd (a p)) (m : ∀ p, a p ∈ S.ops .univ) :
      ∃ b : A, (∀ p, ev p b = a p) ∧ Neutral (ρ b).graph ∧ On I (ρ b).graph := by
    obtain ⟨f, h, o, z⟩ := H.exists_to l fun p => size (m p)
    let b : A := ⟨_, hA.2 ⟨f, h⟩⟩
    rw [← H.eq (link b) h (.of_forall fun _ => rfl)] at o z
    exact ⟨b, fun p => asEnd.injective (he ..), mem_opsIn.1 (size_zero.1 (map_zero H.div ▸ z)), mem_opsIn.1 o⟩
  have old {N n} (m : n ∈ N) v : S.x n v ∈ S.ops N := .inr (.inr ⟨n, m, v, rfl⟩)
  have lies s v : Motives.Split.Lies (gen S) {s} fun p => asEnd (S.x (p s) v) := ⟨.of_forall fun p => .inr ⟨_, old (by simp) v, rfl⟩, fun h => by simp [h]⟩
  obtain ⟨τ, eτ, nτ, oτ⟩ := lift (I := ∅) (a := fun _ => S.param) ⟨.of_forall fun _ => .inr ⟨_, .inl rfl, rfl⟩, by simp⟩ fun _ => .inl rfl
  obtain ⟨i, ei, ni, oi⟩ := lift (I := ∅) (a := fun _ => S.i) ⟨.of_forall fun _ => .inr ⟨_, .inr (.inl rfl), rfl⟩, by simp⟩ fun _ => .inr (.inl rfl)
  choose x ex nx ox using fun s v => lift (lies s v) fun _ => old (Set.mem_univ _) v
  simp only [Finset.coe_empty, Finset.coe_singleton] at oτ oi ox
  have moves (g : Perm Site) s v : g • ρ (x s v) = ρ (x (g s) v) := by
    have h s : H.To (fun p => asEnd (S.x (p s) v)) (asEnd (ρ (x s v))) := by simpa only [← ex, he] using link (x s v)
    exact Op.graph_inj.1 (by simpa using H.perm_eq (g := g) (lies s v) (fun _ => size (old (Set.mem_univ _) v)) (h s) (h (g s)) (.of_forall fun _ => rfl))
  have rank (T : Test) {a} (l : ∀ y, (T.c y).2 ≤ a) (e : Fin T.k ↪ Site) : marking₂ (T.mat (ρ i) fun j v => ρ (x (e j) v)) ≤ hilbert T.p a := by
    let c : Consts L →+* A := (copy.comp (Subring.subtype _)).codRestrict A fun a =>
      hA.2 ((H.exists_to (lies_copy S a.1) fun _ => size_move _ (size_zero.2 a.2)).imp fun _ => And.left)
    have units n := (exists_areUnits L (Fin n → Fin (T.N + 1))).choose_spec.map c
    let w n := packed (fun a b => c ((exists_areUnits L _).choose a b)) (T.power n i x)
    have comm n u a b : Commute (c u) (T.power n i x a b) := Subtype.ext <| funext fun p => by
      have o : On {s | (blocks.symm s).1 = 0} (asEnd ((T.power n i x).map (ev p) a b)).graph := by
        simp only [T.power_map, ei, ex, graph_asEnd]
        exact on_kron (fun _ a b => mem_opsIn.1 (T.mat_mem _ (mem_opsIn.2 (@mem ∅ _ (.inr (.inl rfl))).2)
          (fun _ v => mem_opsIn.2 (mem _ (old (Set.mem_univ _) v)).2) a b)) a b
      rw [Matrix.map_apply, he] at o
      have := on_move (block (p (place 0) + 1)) u.1.graph
      rw [Hom.map_graph] at this
      exact commute_of_indep (On.indep this o (Set.disjoint_left.2 (Set.forall_mem_range.2 fun s => show (blocks.symm (blocks (_, s))).1 ≠ 0 by simp)))
    have norm {M : Lin} [Ranked M] (f : A →+* Op M) n : rk (asEnd (f (w n))).range = marking₂ (T.power n (f i) fun s v => f (x s v)) / (T.N + 1) ^ n := by
      rw [rk_asEnd, map_packed, ← T.power_map, ((units n).map f).matrixRank_eq (M := (T.power n i x).map f) fun _ _ _ _ => (comm ..).map f]
      simp [Nat.cast_add_one_ne_zero]
    have eq n : test S T n = w n := funext fun p => by
      have := map_packed (fun a b => c ((exists_areUnits L _).choose a b)) (T.power n i x) ((Pi.evalRingHom _ p).comp A.subtype)
      rw [T.power_map] at this
      rw [test, ← ei p]; simp only [← ex, he]; exact this.symm
    refine (div_le_div_iff_of_pos_right (c := (T.N + 1 : ℝ)) (by positivity)).1 (H.test ⟨T, rfl⟩ (div_nonneg ?_ (by positivity)) (fun n => ?_) fun n => ⟨_, eq n ▸ link _, ?_⟩)
    · exact (matrixRank_nonneg _).trans ((T.fits l ..).matrixRank_le_of_fits_of_areCopies (S.areCopies Fin.valEmbedding))
    · refine (T.eventually_matrixRank_power_le_hilbert_pow S l n).mono fun p h => ?_
      rw [eq, ← he, norm, div_pow]; simp only [ei, ex]; gcongr
    · rw [norm, T.matrixRank_power_eq_pow oi ox moves e, div_pow]
  have copies {k} (e : Fin k ↪ Site) : AreCopies (ρ τ) (ρ i) fun j => coeffs fun v => ρ (x (e j) v) := by
    have c := AreCommuting.of_forall (fun p : {p : Placement // Injective (p ∘ e)} => ev p) ρ (t := τ) (i := i) (u := fun j => coeffs (x (e j)))
      (fun a b h => asEnd.injective (H.eq (link a) (link b) ((eventually_injOn (Finset.univ.map e)).mono fun p k => by
        rw [← he, ← he, h ⟨p, fun _ _ z => e.injective (k (by simp) (by simp) z)⟩])))
      fun p => by simp only [map_coeffs, eτ, ei, ex]; exact (S.areCopies ⟨_, p.2⟩).areCommuting
    exact ⟨c.1, c.2, c.3, c.4, fun p a => polyRank_le fun _ r c l => rank ⟨_, _, _, p, r, c⟩ l e⟩
  refine ⟨place 0, ρ τ, ρ i, coeffs fun v => ρ (x (place 0) v), ?_, ?_, oτ, oi, by simpa only [entries_coeffs, Set.forall_mem_range] using ox _, fun {ι} _ _ g h => ?_⟩
  · have : τ * t.den = t.num := Subtype.ext (funext fun p => by rw [← he, ← he, map_mul, eτ, map_natCast, map_intCast, S.param_mul])
    simpa using congrArg ρ this
  · rw [entries_coeffs]; rintro _ ((rfl | rfl) | ⟨v, rfl⟩); exacts [nτ, ni, nx ..]
  · simpa [moves] using (copies ((Fintype.equivFin ι).symm.toEmbedding.trans ⟨_, h⟩)).subfamily (Fintype.equivFin ι).toEmbedding

theorem Shared.exists_realisation_hasSwaps (comm : Commute S.param S.i) :
    ∃ (L' : Lin) (_ : World L'), (Neutral : Class L').HasSwaps ∧ Nonempty (Maass.First.Carry L L') ∧ Nonempty (Over (Neutral : Class L') t) := by
  have far {N N'} {a : End L} {b} (o : On {s | (blocks.symm s).1 ∈ Nat.succ '' N} a.graph) (m : b ∈ S.ops N') : Commute a (asEnd b) :=
    commute_of_indep (On.indep o (mem_opsIn.2 (mem b m).2) (Set.disjoint_right.2 (by simp +contextual)))
  have entry n v : S.x n v ∈ (coeffs (S.x n)).entries := by rw [entries_coeffs]; exact ⟨v, rfl⟩
  have central n v := (S.areCopies (ι := Unit) (.punit n)).central () (S.x n v) (entry n v)
  obtain ⟨L', w, swaps, ⟨H⟩⟩ := exists_transfer (gen := gen S) (tests := .range (test S))
    (fun _ _ l => Set.union_subset_union (fun _ o => On.mono o fun _ m => Set.image_mono l m) (Set.image_mono fun _ => .imp_right (.imp_right (.imp fun _ => .imp_left (l ·))))) (by
      rintro N N' _ _ d (o | ⟨a, m, rfl⟩) (p | ⟨b, n, rfl⟩)
      · exact commute_of_indep (On.indep o p ((Set.disjoint_image_of_injective Nat.succ_injective d).preimage fun s => (blocks.symm s).1))
      · exact far o n
      · exact (far p m).symm
      refine Commute.map ?_ asEnd
      obtain rfl | rfl | ⟨j, m, v, rfl⟩ := m <;> obtain rfl | rfl | ⟨k, n, u, rfl⟩ := n
      exacts [.refl _, comm, (central ..).1, comm.symm, .refl _, (central ..).2, (central ..).1.symm, (central ..).2.symm,
        have h := (S.areCopies (Fin.valEmbedding (n := j + k + 1))).commute
        @h ⟨j, by omega⟩ ⟨k, by omega⟩ (by simpa using d.ne_of_mem m n) _ (entry j v) _ (entry k u)])
    (Set.countable_range _) copy (lies_copy S) fun _ _ => size_move _
  exact ⟨L', w, swaps, Maass.First.nonempty_carry H ⟨fun n => blocks (n + 1, place 0), fun _ => by simp⟩ fun N f o => .inl (On.mono o
    (Set.image_subset_iff.2 fun n m => ⟨n, m, congr($(blocks.symm_apply_apply (n + 1, place 0)).1).symm⟩)), nonempty_over S mem H⟩

end SteinbergRankThree.Isogeny.World
