import Gln.GaussianModel.SteinbergRankThree.GaussPoints.MultiplicityLaws
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.TubeComparison

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Hodge Fibre
open scoped ENNReal NNReal

variable {F : Lin} [Tensor F] [Complete F] {V : Hodge.Variety F} {B B' : Fibre V.const} {P : Type} {S : P → Set Site} {a : Letters F}
  {y : P → B.κ.Sub Unit} {y' : P → B'.κ.Sub Unit} {h : B.Arc → ℝ≥0∞} {t : Term F P}

theorem Marked.colength_le (X : Marked V.const S) (fin : V.Finite (Maass.sys X.N X.A)) (o : ∀ p, On (S p) (y p)) (o' : ∀ p, On (S p) (y' p))
    (x : X.Inside y) (x' : X.Inside y') (h : ∀ T I, Poly S T I → rk (I B y) ≤ rk (I B' y')) (ε) :
    B'.colength X.N X.A (X.I B' y') ε ≤ B.colength X.N X.A (X.I B y) ε := by
  refine colength_le_colength fin X.countable X.on_N X.on_A (X.poly.on o) (X.poly.on o') fun _ l m j R n r le => ?_
  have s : V.const (l.source m X.N) := V.const.inf n (Class.finsetInf _ fun _ _ => V.const.perm_mem _ X.const)
  have e (B : Fibre V.const) (I) : exc (B.c (l.source m X.N)) (l.words m B X.N I j ⊔ B.c R) = rk (l.source m X.N) - rk (l.words m B X.N I j ⊔ B.c R) := by
    rw [excess_eq_rank_sub_rank_inf₂, inf_eq_right.2 (sup_le (a := l.words ..) inf_le_left (B.c.mono r s le)), B.c.rk_eq s]
  rw [e, e, ← l.specialised_ideal_words_eq_words n X.const X.on_N (X.poly.on o) x, ← l.specialised_ideal_words_eq_words n X.const X.on_N (X.poly.on o') x']
  exact sub_le_sub_left (h _ _ (.sup ((X.poly.poly_parametrisedWords l n X.const X.on_N m j).mono (Set.subset_univ _)) (.const r (on_univ R)))) _

theorem Fibre.mult_zero (fin : a.Finite V) (W : Whole V) : B.mult a 0 = 0 := by
  have k : B.Approach a 0 fun _ s => B.c (a.power V.const s).1.source := ⟨⟨by simp, by simp⟩, fun _ _ => ideals_unit⟩
  have e (δ) (p : 0 < δ) : B.meanColength a (fun s => B.c (a.power V.const s).1.source) δ = 0 := by
    simp [meanColength, colength_top (finite_source fin _) p.le, ← Pi.zero_def]
  exact (k.mult_le fin W fun δ p => (e δ p).le).antisymm ((e 1 one_pos).ge.trans (ideals_unit.le_mult fin one_pos))

theorem Fibre.le_mult_smul (fin : a.Finite V) {c : ℝ≥0} (p : 0 < c) : c ^ 2 * B.mult a h ≤ B.mult (c • a) (c • h) := by
  have z : (0 : ℝ) < c := p
  refine (le_div_iff₀' (by positivity)).1 (mult_le fun I ε e i => (le_div_iff₀' (by positivity)).2 ?_)
  refine le_of_eq_of_le ?_ (Ideals.le_mult (I := fun s => I (s * c)) (fun X m => fin X (Finsupp.support_smul m))
    ⟨fun s => by simpa only [Letters.power_smul] using i.le _, fun w x l => ?_⟩ e)
  · rw [meanColength, ← (isScaleMean _ (bounded fin I ε)).2 c z, ← smul_eq_mul, ← _root_.map_smul, meanColength]
    congr 1; ext s; simp only [Letters.power_smul, Pi.smul_apply, smul_eq_mul]; field_simp
  · refine ((i.under w (x / c) ?_).comp ((tendsto_id.atTop_mul_const z).prodMap tendsto_id)).congr fun q => ?_
    · rw [ENNReal.ofReal_div_of_pos z, ENNReal.ofReal_coe_nnreal, ENNReal.lt_div_iff_mul_lt (by simp [p.ne']) (by simp), mul_comm]; exact l
    · simp [Letters.power_smul, mul_assoc, mul_div_cancel₀ _ z.ne']

theorem Term.mult_le (fin : a.Finite V) (W : Whole V) (u : t.Uses V.const a) (v : t.Valid B y) (v' : t.Valid B' y') (c : ∀ p, (S p).Countable)
    (o : ∀ p, On (S p) (y p)) (o' : ∀ p, On (S p) (y' p)) (h : ∀ T I, Poly S T I → rk (I B y) ≤ rk (I B' y')) :
    B'.mult a (t.order B' y') ≤ B.mult a (t.order B y) :=
  (v'.approach u c o').mult_le fin W fun δ p => le_trans (meanColength_le fin (.of_forall fun s => by
    simpa using Marked.colength_le _ (by simpa using fin.finite_power s) o o' ((v.inside o δ s).adaptedMarked_inside (a.power V.const s)) ((v'.inside o' δ s).adaptedMarked_inside _) h δ))
    (((v.approach u c o).ideals δ p).le_mult fin p)

open Classical in
def Whole.multiplicity (W : Whole V) : Multiplicity V where
  mult {B} := B.mult
  eq := rfl
  zero fin := mult_zero fin W
  le_volume fin _ := mult_le fun _ _ _ _ => meanColength_le_volume fin
  smul {B a h} c fin _ := by
    have f : (c • a).Finite V := fun X m => fin X (Finsupp.support_smul m)
    obtain rfl | p := eq_zero_or_pos c
    · simpa using mult_zero f W
    refine le_antisymm ?_ (le_mult_smul fin p)
    simpa [p.ne', inv_mul_le_iff₀ (show (0 : ℝ) < c ^ 2 by positivity)] using le_mult_smul (h := c • h) f (inv_pos.2 p)
  mults {B} := B.mults
  single fin _ := mults_singleton fin
  anti fin o l := mults_anti fin W (fun h m => (o h (l m)).reached) l
  super fin o p := mults_super fin W fun h m => ((Finset.mem_union.1 m).elim (o h) (p h)).reached
  absorb fin o p := mults_absorb fin W (by simpa [p.reached] using fun h m => (o h m).reached)
  cover fin o := mults_cover fin W fun h m => (o h m).reached
  specialise {B a b g h Γ z z'} fin oh og v le special := by
    classical
    obtain ⟨t, ut, ht⟩ := oh.exists_term (Sum.inl (β := Γ.params))
    obtain ⟨u, uu, hu⟩ := og.exists_term (Sum.inl (β := Γ.params))
    let π (C) : B.κ.Sub Unit ⊕ Γ.params := if m : C ∈ Γ.params then .inr ⟨C, m⟩ else .inl ⊥
    let y (z : B.Pt) : B.κ.Sub Unit ⊕ Γ.params → z.κ.Sub Unit := Sum.elim (z.j ·) (z.x ·.1)
    let s := t.inf a (u.add (Γ.term π))
    have k (z : B.Pt) : s.Valid z.fibre (y z) ∧ s.order z.fibre (y z) = fun w => h w.down ⊓ (g w.down + Γ.order z.rat w) := by
      have l (N Y) (n : V.const N) (l : Y ≤ B.c N) : y z (.inl Y) ≤ z.fibre.c N := (z.j.mono l).trans (z.const n).ge
      have a := ht z.fibre (y z) (·.down) l fun _ _ _ _ => rfl
      have b := hu z.fibre (y z) (·.down) l fun _ _ _ _ => rfl
      have c := v.term (x := z.rat) (π := π) (y := y z) fun C m => by simp [y, π, m]
      exact ⟨⟨a.1, b.1, c.1⟩, congr($(a.2) ⊓ ($(b.2) + $(c.2)))⟩
    choose S _ c o using fun Y : B.κ.Sub Unit => On.exists_countable (on_univ Y)
    choose T _ d n using fun C : Γ.params => On.exists_countable (on_univ C.1)
    have e (z : B.Pt) : ∀ p, On (Sum.elim S T p) (y z p) := Sum.rec (fun Y => z.j.on (o Y)) fun C => z.x.on (n C)
    rw [← (k z).2, ← (k z').2]
    exact Term.mult_le fin W (ut.inf ((uu.add (Γ.uses π)).mono le)) (k z).1 (k z').1 (Sum.rec c d) (e z) (e z') fun _ _ i =>
      i.rk_le_of_leOn special o (fun C => e z (.inr C)) fun C => e z' (.inr C)
  extend {B a h} z fin o := by
    obtain ⟨t, u, k⟩ := o.exists_term id
    obtain ⟨v, e⟩ := k B id id (by simp) (by simp)
    obtain ⟨v', e'⟩ := k z.fibre (z.j ·) (·.down) (fun N Y n l => (z.j.mono l).trans (z.const n).ge) fun _ _ _ _ => rfl
    choose S _ c o using fun Y : B.κ.Sub Unit => On.exists_countable (on_univ Y)
    have r (T I) (i : Poly S T I) : rk (I z.fibre (z.j ·)) = rk (I B id) := (congrArg rk (i.map (y := id) z)).trans (z.j.rk_eq _)
    refine (congrArg _ e'.symm).trans (.trans (le_antisymm ?_ ?_) (congrArg _ e))
    exacts [Term.mult_le fin W u v v' c o (fun Y => z.j.on (o Y)) fun T I i => (r T I i).ge,
      Term.mult_le fin W u v' v c (fun Y => z.j.on (o Y)) o fun T I i => (r T I i).le]

end SteinbergRankThree.Gauss
