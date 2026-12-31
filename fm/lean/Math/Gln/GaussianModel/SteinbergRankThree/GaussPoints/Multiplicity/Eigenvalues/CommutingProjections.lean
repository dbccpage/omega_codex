import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Eigenvalues.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.EigenvalueTheorem

noncomputable section
namespace SteinbergRankThree.Gauss.MatrixValuedPoint
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField RankTwoForms.Eigen
open scoped ENNReal

variable {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {F E : Lin} [Tensor F] [Tensor E] {k : SubField F} {e : Maass.PPoint k E}
  {R S : Set Site}

theorem commuting_projAlong {X C : E.Sub ι} {Z : E.Sub μ} (c : R.Countable) (i : IsCompl X C) (h : Commuting R X Z) (h' : Commuting R C Z) :
    Commuting R (projAlong i).graph Z := by
  rw [Commuting.iff_eventually c] at *
  filter_upwards [h, h'] with g a b
  generalize perm g Z = Y at a b
  rw [← preserves_iff_rk, preserves_iff_le]
  have d : X.tens Y ⊓ C.tens Y = ⊥ := bot_unique fun v m => by
    simp only [mem_inf, mem_tens] at m
    exact mem_bot.2 (funext fun p => congrFun (mem_bot.1 (i.inf_eq_bot.le (mem_inf.2 ⟨m.1.1 p.2, m.2.1 p.2⟩))) p.1)
  have s : X.tens Y ⊔ C.tens Y = Y.right ι := eq_of_le_of_rk_le (sup_le inf_le_right inf_le_right) (by
    have p := rk_sup_add_inf (X.tens Y) (C.tens Y)
    have q := rk_sup_add_inf X C
    simp only [d, i.sup_eq_top, i.inf_eq_bot, rk_top, rk_bot, add_zero] at p q
    rw [rk_right, p, q]; linarith)
  refine s.ge.trans (sup_le (fun v m => ?_) fun v m => ?_) <;> rw [mem_tens] at m
  · simpa [fun k => (projAlong_eq_self i).2 (m.1 k)] using m.2
  · simp [fun k => (projAlong_eq_zero i).2 (m.1 k)]

variable (x : MatrixValuedPoint e R) {X X' : F.Sub ι} {Y : F.Sub κ}

theorem apply_mono (o : On Rᶜ X) (o' : On Rᶜ X') (l : X ≤ X') : x X ≤ x X' := by simpa using x.le_comap (f := 1) o o' (by simpa)

theorem on_apply (o : On Rᶜ X) (s : On S X) (c : R.Countable) : On (R ∪ S) (x X) := by
  obtain ⟨T, l, t, s⟩ := On.exists_countable s
  refine On.mono ((on_iff (c.union t)).2 fun g f => ?_) (by grind)
  rw [← x.map_perm o fun s m => f s (.inl m), On.fixed s fun s m => f s (.inr m)]

def ring (c : R.Countable) : OpRing E := commutant c fun Z => ∀ {κ : Type} [Finite κ] {Y : F.Sub κ}, On Rᶜ Y → Commuting R Z (x Y)

theorem mem_ring (c : R.Countable) {a : E.Map ι κ} (o : On Rᶜ a.graph) : (x.ring c).Mem a := fun _ => .of_off o

theorem projAlong_mem_ring (c : R.Countable) {C} (o : On Rᶜ X) (o' : On Rᶜ C) (i : IsCompl (x X) C) : (x.ring c).Mem (projAlong i) :=
  fun h => commuting_projAlong c i (h o).symm (.of_off o')

variable (exact : ∀ {ι : Type} [Finite ι] {X : F.Sub ι}, On Rᶜ X → rk (x X) = rk X)
include exact

theorem apply_const (o : On Rᶜ X) (m : k X) : x X = e X := (eq_of_le_of_rk_le (x.const o m) (by rw [exact o, e.rk_eq m])).symm

theorem commuting (c : R.Countable) (o : On Rᶜ X) (o' : On Rᶜ Y) : Commuting R (x X) (x Y) := by
  rw [Commuting.iff_eventually c]
  filter_upwards [eventually_fix R, (Commuting.iff_eventually c).1 (Commuting.of_off (Y := Y) o)] with g f l
  have p : On Rᶜ (perm g Y) := by simpa only [g.image_compl, Site.image_of_fix f] using On.image o' g
  have t : On Rᶜ (X.tens (perm g Y)) := Class.tens _ o p
  rw [← x.map_perm o' f, exact o, exact p]
  refine l.trans ((exact t).ge.trans (rk_mono fun v m => mem_tens.2 ⟨fun k => ?_, fun i => ?_⟩))
  · simpa using x.le_comap (f := .pull (·, k)) t o (fun v m => by simpa using (mem_tens.1 m).1 k) m
  · simpa using x.le_comap (f := .pull (i, ·)) t p (fun v m => by simpa using (mem_tens.1 m).2 i) m

theorem commutes_ring (c : R.Countable) : (x.ring c).Commutes R := fun a b => a fun o => b (x.commuting exact c o)

attribute [irreducible] ring

theorem apply_pack {Φ : F.Sub (ι ⊕ Unit)} (c : R.Countable) (m : k Φ) (p : IsPacking Φ) (q : IsPacking (e Φ)) (o : On Rᶜ X) (s : On S X)
    (t : On (R ∪ S)ᶜ Φ) : x (pack Φ X) = pack (e Φ) (x X) := by
  have key {L : Lin} [Tensor L] {Φ : L.Sub (ι ⊕ Unit)} (p : IsPacking Φ) (X : L.Sub ι) : rk (Φ ⊓ X.comap .fst) = rk (pack Φ X) := by
    have e : rk (Φ ⊓ X.comap .fst ⊓ ker .snd) + rk (pack Φ X) = rk (Φ ⊓ X.comap .fst) := Ranked.rank_exact ..
    rw [inf_right_comm, p.injective] at e; simpa using e.symm
  have f : On Rᶜ Φ := On.mono t (by grind)
  have u : On Rᶜ (Φ ⊓ X.comap .fst) := Class.inf _ f (Class.comap _ o)
  have v : On Rᶜ (pack Φ X) := Class.pack _ f o
  have r : rk (pack (e Φ) (x X)) = rk (pack Φ X) := by
    rw [p.rk_pack (On.indep s t (by grind)), q.rk_pack (On.indep (x.on_apply o s c) (e.on m t) (by grind)), exact o]
  have h : x (Φ ⊓ X.comap .fst) = e Φ ⊓ (x X).comap .fst :=
    eq_of_le_of_rk_le (le_inf (x.apply_const exact f m ▸ x.apply_mono u f inf_le_left) (x.le_comap u o inf_le_right)) (by rw [exact u, key p, key q, r])
  refine (eq_of_le_of_rk_le ?_ (by rw [exact v, r])).symm
  rw [pack, ← h, map_le_iff]; exact x.le_comap u v (map_le_iff.1 le_rfl)

end SteinbergRankThree.Gauss.MatrixValuedPoint
