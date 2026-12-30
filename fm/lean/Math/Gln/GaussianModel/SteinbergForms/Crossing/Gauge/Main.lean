import Gln.GaussianModel.SteinbergForms.Crossing.Gauge.FreeGauge
import Gln.GaussianModel.SteinbergForms.Crossing.Stokes.ImageQuotient

noncomputable section

namespace SteinbergForms.Lifting.Degrees.Mod
open CategoryTheory Limits RamanujanBound Finset
variable {B J : Type} [Ring B] [Algebra ℚ B] {A : Degrees B J} {C : Type*} [Category* C] [Abelian C] [SemiLength C] {n : ℕ}

theorem homology_units (N : A.Mod C) {a : ℕ → J} {y : Fin n → B} (h : A.IsChain a y) {w : Fin n → Bˣ} (c : ∀ i j, Commute (w i) (w j)) (d : ∀ i j, Commute (y i) (w j))
    (m : ∀ i a, (w i).1 ∈ A.hom a a ∧ (w i)⁻¹.1 ∈ A.hom a a) : N.homology a (fun i => w i * y i) = N.homology a y := by
  let t (I : Finset (Fin n)) := I.noncommProd w fun i _ j _ _ => c i j
  have k (I) : (∀ i, Commute (y i) (t I)) ∧ ∀ a, (t I).1 ∈ A.hom a a ∧ (t I)⁻¹.1 ∈ A.hom a a :=
    noncommProd_induction _ _ _ (fun t : Bˣ => (∀ i, Commute (y i) t) ∧ ∀ a, t.1 ∈ A.hom a a ∧ t⁻¹.1 ∈ A.hom a a)
      (fun _ _ p q => ⟨fun i => (p.1 i).mul_right (q.1 i), fun a => ⟨A.mul_mem (p.2 a).1 (q.2 a).1, A.mul_mem (q.2 a).2 (p.2 a).2⟩⟩)
      ⟨fun _ => .one_right _, fun a => ⟨A.one_mem a, A.one_mem a⟩⟩ fun j _ => ⟨(d · j), m j⟩
  let e := biproduct.mapIso fun I : Finset (Fin n) => (⟨N.act (a #I) (a #I) (t I), N.act _ _ (t I)⁻¹.1, by simp [← N.act_mul ((k I).2 _).2 ((k I).2 _).1],
    by simp [← N.act_mul ((k I).2 _).1 ((k I).2 _).2]⟩ : _ ≅ _)
  rw [homology, homology, ← rank_epi_comp e.hom, ← rank_comp_mono (N.koszul a y) e.hom]
  congr 3; ext K I
  simp only [e, koszul, biproduct.mapIso_hom, biproduct.ι_map_assoc, Category.assoc, biproduct.map_π, biproduct.matrix_π, biproduct.matrix_π_assoc, biproduct.ι_desc,
    biproduct.ι_desc_assoc, Preadditive.comp_sum, Preadditive.sum_comp]
  refine sum_congr rfl fun i l => ?_
  split_ifs with e
  · subst e
    rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, ← N.act_mul (A.mul_mem (m i _).1 (h.erase l)) ((k _).2 _).1, ← N.act_mul ((k _).2 _).1 (h.erase l), mul_assoc,
      ((k _).1 i).eq, ← mul_assoc, ← Units.val_mul, show w i * t (K.erase i) = t K from mul_noncommProd_erase K l w _]
  · simp

end SteinbergForms.Lifting.Degrees.Mod

namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lifting FilledFibreForms Nets
open SteinbergRankThree (Bop)
open Divisor (hodge)
open AddMonoidAlgebra (single single_mul_single)
open Poles (axis)

theorem exists_leaving {S U : Set Site} (s : S.Countable) (u : U.Countable) (d : Disjoint S U) : ∃ l : Filter (Equiv.Perm Site), l.NeBot ∧
    ∀ T : Set Site, T.Countable → ∃ τ : Equiv.Perm Site, (∀ x ∈ S, τ x = x) ∧ (∀ x ∈ T, τ x ∉ U) ∧ ∀ᶠ π in l, ∀ x ∈ T, π x = τ x := by
  have k {S : Set Site} (c : S.Countable) := Cardinal.mk_compl_of_infinite S (c.le_aleph0.trans_lt Cardinal.aleph0_lt_mk)
  obtain ⟨e⟩ := Cardinal.eq.1 ((k s).trans (k (s.union u)).symm)
  classical
  let j (x) : Site := if h : x ∈ S then x else e ⟨x, h⟩
  have inj : Function.Injective j := fun x y h => by
    dsimp only [j] at h; split_ifs at h with a b b
    exacts [h, ((e _).2 (.inl (h ▸ a))).elim, ((e _).2 (.inl (h ▸ b))).elim, congrArg Subtype.val (e.injective (Subtype.ext h))]
  choose τ h using fun T : {T : Set Site // T.Countable} => Site.exists_extend (s.union T.2) inj.injOn
  have : IsDirectedOrder {T : Set Site // T.Countable} := ⟨fun a b => ⟨⟨_, a.2.union b.2⟩, Set.subset_union_left, Set.subset_union_right⟩⟩
  have : Nonempty {T : Set Site // T.Countable} := ⟨_, s⟩
  refine ⟨map τ atTop, inferInstance, fun T t => ⟨τ ⟨T, t⟩, fun x m => by simp [h _ x (.inl m), j, m], fun x m => ?_,
    (eventually_ge_atTop ⟨T, t⟩).mono fun V l x m => (h V x (.inr (l m))).trans (h _ x (.inr m)).symm⟩⟩
  rw [h _ x (.inr m)]; dsimp only [j]; split_ifs with a
  exacts [d.notMem_of_mem_left a, fun m => (e _).2 (.inr m)]

variable [SteinbergRankThree.Datum] {n W : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {Z : Y.Pt → Bool} {S T U : Set Site}

namespace Gauge
variable (G : Gauge Y Z S) (b : Y.Arrow S)

theorem exists_copy (s : S.Countable) (u : U.Countable) (d : Disjoint S U) : ∃ φ : G.A.B →+* Y.Germ, ∃ l : Filter (Equiv.Perm Site), l.NeBot ∧
    (∀ᶠ π in l, ∀ x ∈ S, π x = x) ∧ (∀ s, ∀ᶠ π in l, π • G.φ s = φ s) ∧ ∀ a ∈ Y.ring, Off S a → ∀ᶠ π in l, Off (S ∪ U) (π • a) := by
  obtain ⟨l, _, h⟩ := exists_leaving s u d
  have k (s) : ∃ f, ∀ᶠ π in l, π • G.φ s = f := by
    obtain ⟨a, ⟨⟨_, m⟩, -⟩, e⟩ := G.germ s
    obtain ⟨T, t, o⟩ := Y.exists_on m
    obtain ⟨τ, -, -, k⟩ := h T t
    exact ⟨τ • G.φ s, k.mono fun π k => e ▸ congrArg Germ.ofFun (funext fun y => Bop.On.congr (o y) k)⟩
  choose φ k using k
  refine ⟨.mk' ⟨⟨φ, (k 1).exists.elim fun π e => e.symm.trans ((congrArg _ G.φ.map_one).trans (congrArg Germ.ofFun (smul_one π)))⟩, fun x y => ?_⟩ fun x y => ?_, l, ‹_›,
    let ⟨_, f, _, k⟩ := h S s; k.mono fun _ k x m => (k x m).trans (f x m), k, fun a ⟨_, m⟩ off => ?_⟩
  · obtain ⟨π, a, b, c⟩ := ((k (x * y)).and ((k x).and (k y))).exists
    simp only [← a, ← b, ← c, map_mul]
    exact (G.φ x).inductionOn₂ (G.φ y) fun f g => congrArg Germ.ofFun (smul_mul' π f g)
  · obtain ⟨π, a, b, c⟩ := ((k (x + y)).and ((k x).and (k y))).exists
    simp [← a, ← b, ← c]
  · obtain ⟨T, t, o⟩ := Y.exists_on m
    obtain ⟨τ, f, out, k⟩ := h _ (s.union t)
    refine k.mono fun π k => (off.perm fun x m => (k x (.inl m)).trans (f x m)).union fun y => ?_
    rw [Pi.smul_apply, Bop.On, Bop.val_perm, ← Hom.map_graph]
    exact On.mono (On.image (o y) π) (Set.image_subset_iff.2 fun x m => show π x ∉ U from k x (.inr m) ▸ out x (.inr m))

theorem exists_move (s : S.Countable) (u : U.Countable) (d : Disjoint S U) {ν} (F : Functional G.sides ν W) (long : F.IsLong) :
    ∃ (G' : Gauge Y Z (S ∪ U)) (F' : Functional G'.sides ν W), F'.IsLong ∧ (G'.image (b.widen Set.subset_union_left)).number F' = (G.image b).number F ∧
      ∀ W, (G'.image (b.widen Set.subset_union_left)).defect W = (G.image b).defect W := by
  obtain ⟨φ, l, _, fix, same, off⟩ := G.exists_copy s u d
  have sec {f D} : f ∈ Y.sec S D → ∀ᶠ π in l, π • f ∈ Y.sec (S ∪ U) D := fun ⟨a, i, o, e⟩ => (off a ⟨_, i.mem⟩ o).mono fun π o => ⟨π • a, i.perm π, o, e ▸ rfl⟩
  let G' : Gauge Y Z (S ∪ U) := { G with
    le := G.le.trans Set.subset_union_left
    φ
    germ x := by
      obtain ⟨a, ⟨m, o⟩, e⟩ := G.germ x
      obtain ⟨π, o, k⟩ := ((off a m o).and (same x)).exists
      exact ⟨π • a, ⟨m.imp fun _ => Y.perm_mem π, o⟩, k ▸ e ▸ rfl⟩
    mem m := let ⟨_, m, e⟩ := ((sec (G.mem m)).and (same _)).exists; e ▸ m
    unit k i := by
      obtain ⟨w, e, a, b⟩ := G.unit k i
      obtain ⟨π, k, m⟩ := ((same (G.A.x k i)).and ((sec a).and (sec b))).exists
      exact ⟨Units.map ⟨⟨(π • ·), congrArg Germ.ofFun (smul_one π)⟩, fun f g => f.inductionOn₂ g fun f g => congrArg Germ.ofFun (smul_mul' π f g)⟩ w, k ▸ e ▸ rfl, m⟩
    scalar := G.scalar.imp fun c ⟨o, e, k⟩ => ⟨o, (same _).exists.elim fun π h => h.symm.trans (by rw [e]; exact congrArg Germ.ofFun (funext fun _ => Bop.On.fixed o (by simp))), k⟩
    low m := (same _).exists.elim fun π e => e ▸ (G.low m).perm π }
  have key (m : G.A.degrees.Block) : ∃ π : Equiv.Perm Site, (∀ a, perm π ((G.image b).V a) = (G.image b).V a) ∧
      (blockMap fun i j => (G'.rep b.target).act (m.src i) (m.tgt j) (m.entry i j)) = (perm π).onMap (blockMap fun i j => (G.rep b.target).act _ _ (m.entry i j)) := by
    obtain ⟨π, fix, e⟩ := (fix.and (eventually_all.2 fun i => eventually_all.2 fun j => same (m.entry i j))).exists
    refine ⟨π, fun a => (on_iff s).1 (Class.HasMap.image (On.mono ((b.acts a).on b.on) (Set.union_subset G.le le_rfl)) (On.mono (Y.on_frame _) G.le)) π fix,
      .trans (congrArg _ (funext₂ fun i j => ?_)) (onMap_blockMap ..).symm⟩
    obtain ⟨f, c, -, k⟩ := G.exists_form (m.mem i j)
    obtain ⟨-, a, k⟩ := k b.target
    rw [k, ← Y.act_perm a.mem a.off fun x m => fix x (G.le m), ← Y.actGerm_coe ⟨Y.perm_mem π a.mem, a.off.perm fun x m => fix x (G.le m)⟩]
    exact congrArg (Y.actGerm _ _) ((e i j).symm.trans (congrArg (π • ·) c.symm))
  refine ⟨G', F, long, congrArg F.number (funext₂ fun θ m => ?_), fun W => (defect_of_ranks (c := 1) (funext fun m => ?_) W).trans (one_mul _)⟩ <;>
    obtain ⟨π, fix, e⟩ := key m
  · refine .trans ?_ (len_move π ..)
    rw [move_act, ← e, move_lat, hom_sigma, move_ball]; simp only [fix]; rfl
  · rw [one_smul, Rep.Pair.ranks_mod, Rep.Pair.ranks_mod]
    refine .trans ?_ ((perm π).excess_hom_eq ..)
    rw [GaussianFoundations.Hom.map_image, ← e, hom_sigma, hom_sigma]; simp only [fix, Pi.bot_apply, Lax.map_bot]; rfl

variable [HasRationals K] (G : Gauge Y Z T) (c : T.Countable)

def toFree : G.A.B →+* (Y.cox c).Sum := AddMonoidAlgebra.singleZeroRingHom.comp (G.φ.codRestrict _ G.germ)

theorem toFree_mem {a s} (m : s ∈ G.A.sec a) : G.toFree c s ∈ Free.low Y c 0 a := Free.single_mem (D := 0) (G.mem m) (by simp)

theorem exists_ratio (k) : ∃ w : Fin n → (Y.cox c).Sumˣ, (∀ i, w i * G.toFree c (G.A.x k i) = (Free.nets Y c).x k i) ∧ (∀ i j, Commute (w i) (w j)) ∧
    (∀ s j, Commute (G.toFree c s) (w j)) ∧ ∀ i, (w i).1 ∈ Free.low Y c 0 0 ∧ (w i)⁻¹.1 ∈ Free.low Y c 0 0 := by
  choose u e p q using G.unit k
  let v (i) : (Y.cox c).Rˣ := ⟨⟨_, Y.mem_germs (p i)⟩, ⟨_, Y.mem_germs (q i)⟩, Subtype.ext (u i).3, Subtype.ext (u i).4⟩
  have h (i) : G.φ.codRestrict _ G.germ (G.A.x k i) = (v i).1 := Subtype.ext (e i).symm
  have d (s j) : Commute (G.φ.codRestrict _ G.germ s) (v j)⁻¹.1 := .units_inv_right (h j ▸ (G.A.x_comm k j s).symm.map _)
  refine ⟨fun i => ⟨single (axis k i) (v i)⁻¹.1, single (-axis k i) (v i).1, by simp [single_mul_single]; rfl, by simp [single_mul_single]; rfl⟩,
    fun i => (single_mul_single ..).trans (by rw [h, Units.inv_mul, add_zero]),
    fun i j => .units_of_val (AddMonoidAlgebra.single_commute_single (.all ..) (.units_inv_left (h i ▸ d _ j))),
    fun s j => AddMonoidAlgebra.single_commute_single (.all ..) (d s j), fun i => ⟨Free.single_mem (q i) (by simp), Free.single_mem (p i) (by simp)⟩⟩

def freeHom : G.A.Hom (Free.nets Y c) (.id _) 1 where
  φ := G.toFree c
  mem := G.toFree_mem c
  net k := by
    obtain ⟨w, e, -, d, m⟩ := G.exists_ratio c k
    refine ⟨⟨fun i _ => Lifting.Forms.mem_hom (G.toFree_mem c (G.A.x_mem k i)) (Pi.single_add ..).symm, fun i j => (G.A.x_comm ..).map _⟩, fun i =>
      ⟨Pi.single (i k) (w (i k) * (Free.nets Y c).x k.rev (i k.rev)), ?_, fun j l => ?_, fun j l _ => ?_⟩⟩
    · rw [Fintype.sum_eq_single (i k) fun _ z => by rw [Pi.single_eq_of_ne z, mul_zero], Pi.single_eq_same, ← mul_assoc, (d ..).eq, e, Degrees.Grid.pure_two, pow_one]
      fin_cases k
      exacts [rfl, (Free.nets Y c).x_comm 0 _ _]
    all_goals rw [Pi.single_apply (i k)]; split_ifs
    exacts [(d ..).symm.mul_left ((Free.nets Y c).x_comm ..), .zero_left _,
      Lifting.Forms.mem_hom ((Free.nets Y c).mul_mem (m (i k)).1 ((Free.nets Y c).x_mem k.rev (i k.rev))) (by ext x; fin_cases k <;> fin_cases x <;> simp), zero_mem _]

section
variable {δ : ℝ} (p : 0 < δ) (ρ : (Y.cox c).Action Y S) (res : ∀ g, ρ.res g = g.1) (le : S ⊆ T) (b : Y.Arrow S)

include res in
theorem eval_toFree (s) : ρ.eval (G.toFree c s) = G.φ s := (ρ.eval_single ..).trans (by simp [res])

theorem ranks_free (θ) (m : G.A.degrees.Block) (e : (Fin 2 → ℕ) → _) (z : e = fun a => a) (h) :
    (Free.nets Y c).degrees.depthRanks ((Free.gauge Z p ρ res le).image b).R.act ((Free.gauge Z p ρ res le).image b).V θ
      ⟨fun i => e (m.src i), fun j => e (m.tgt j), fun i j => G.toFree c (m.entry i j), h⟩ =
    G.A.degrees.depthRanks (G.image (b.widen le)).R.act (G.image (b.widen le)).V θ m := by
  subst z; simp only [Degrees.depthRanks, G.eval_toFree c ρ res]

theorem defect_free (W) : ((Free.gauge Z p ρ res le).image b).defect W = (G.image (b.widen le)).defect W := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨w, e, cw, d, m⟩ := G.exists_ratio c k
  rw [← funext e, Degrees.Mod.homology_units _ ⟨fun i _ => Lifting.Forms.mem_hom (G.toFree_mem c (G.A.x_mem k i)) (by simp [Pi.single_add, add_assoc]),
    fun _ _ => (G.A.x_comm ..).map _⟩ cw (fun _ => d _) fun i _ => ⟨Lifting.Forms.mem_hom (m i).1, Lifting.Forms.mem_hom (m i).2⟩]
  simp only [Degrees.Mod.homology, Degrees.Mod.koszul, Rep.Stable.mod, Rep.Pair.mod, G.eval_toFree c ρ res]; rfl

end

omit [SteinbergRankThree.Datum] in
variable (n W) in
theorem exists_free : ∃ V : ℕ, ∀ [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] [HasRationals K] {Y : Fibre n K} {Z S T} (G : Gauge Y Z T) {c : T.Countable} {δ} (p : 0 < δ)
    (ρ : (Y.cox c).Action Y S) (res) (le : S ⊆ T) (b : Y.Arrow S) {ν} (F : Functional G.sides ν W), F.IsLong → δ ≤ G.δ →
    ∃ F' : Functional (Free.gauge Z p ρ res le).sides ν V, F'.IsLong ∧ ((Free.gauge Z p ρ res le).image b).number F' = (G.image (b.widen le)).number F ∧
      ∀ W, ((Free.gauge Z p ρ res le).image b).defect W = (G.image (b.widen le)).defect W := by
  refine (Functional.comap Unit (Fin 2) n W Unit (Fin 2) n 1 (.id _)).imp fun V h _ K _ _ _ Y Z S T G c δ p ρ res le b ν F long l => ?_
  let E := Free.gauge Z p ρ res le
  obtain ⟨F', k, same⟩ := h F (S' := E.sides) (G.freeHom c) id fun _ => ⟨⟨1, Free.exists_power_mul (by
      obtain ⟨x, -, e, k⟩ := G.scalar
      exact pow_one (M := (Y.cox c).Sum) _ ▸ Submodule.subset_span ⟨0, _, by simpa using G.mem G.parts.ϖ_mem, ⟨_, e.symm, .of_forall fun _ =>
        Bop.norm_le_iff.2 (SteinbergRankThree.Divisible.mono (by simpa [SteinbergRankThree.Divisible] using k Unit (ball 0)) l)⟩, rfl⟩)⟩,
    fun m => Submodule.subset_span ⟨0, _, by simpa using G.mem ((G.parts.isIdeal _).le _ m), (G.low m).mono fun _ => by dsimp; split_ifs <;> simp [l], rfl⟩⟩
  refine ⟨F', k long, congrArg (limsup · atTop) (funext fun θ => congrArg (· / θ) ((same _).trans (congrArg F ?_))), G.defect_free c p ρ res le b⟩
  exact funext fun m => G.ranks_free c p ρ res le b θ m _ (funext zero_add) _

omit [SteinbergRankThree.Datum] in
variable (n W) in
theorem exists_near : ∃ C : ℕ, ∀ [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] [HasRationals K] {Y : Fibre n K} {Z S} {G G' : Gauge Y Z S} (b : Y.Arrow S) {ν}
    {F : Functional G.sides ν W} {F' : Functional G'.sides ν W}, S.Countable → F.IsLong → F'.IsLong →
    (∀ W, (G.image b).defect W = (G'.image b).defect W) ∧ |(G.image b).number F - (G'.image b).number F'| ≤ C * (G.image b).defect C := by
  obtain ⟨V, free⟩ := exists_free n W
  obtain ⟨C, unique⟩ := Functional.unique.{1} Unit (Fin 2) n V
  refine ⟨C + 2 * V, @fun _ K _ _ _ Y Z S G G' b ν F F' s long long' => ?_⟩
  obtain ⟨u, d⟩ := Y.exists_monomials s
  obtain ⟨H, E, l, n₁, d₁⟩ := G.exists_move b s u.countable d F long
  obtain ⟨H', E', l', n₂, d₂⟩ := G'.exists_move b s u.countable d F' long'
  let ρ := Y.action u (s.union u.countable) G.le le_rfl d
  obtain ⟨P, p, n₃, d₃⟩ := free H (lt_min H.pos H'.pos) ρ (fun _ => rfl) Set.subset_union_left b E l inf_le_left
  obtain ⟨P', p', n₄, d₄⟩ := free H' (lt_min H.pos H'.pos) ρ (fun _ => rfl) Set.subset_union_left b E' l' inf_le_right
  simp only [← n₁, ← n₂, ← n₃, ← n₄, ← d₁, ← d₂, ← d₃, ← d₄, implies_true, true_and]
  generalize Gauge.image _ b = M
  have mono {U} (l : U ≤ C + 2 * V) : (U : ℝ) * M.defect U ≤ U * M.defect (C + 2 * V) := mul_le_mul_of_nonneg_left (defect_le_defect _ l) U.cast_nonneg
  have : |M.number P - M.number P'| ≤ C * M.defect C + 2 * V * M.defect V :=
    ge_of_tendsto (((M.lattice.tends.defect C).const_mul _).add ((M.lattice.tends.defect V).const_mul _)) <| (eventually_gt_atTop 0).mono fun θ pos => by
      have a := abs_le.1 (M.abs_number_sub_le p pos)
      have b := abs_le.1 (M.abs_number_sub_le p' pos)
      have c := abs_le.1 (unique P P' (M.adic.tors (P := M.lattice.cut θ) fun _ => le_rfl))
      simp only [id, abs_le]
      exact ⟨by linear_combination a.1 + b.2 + c.1 / θ, by linear_combination a.2 + b.1 + c.2 / θ⟩
  push_cast; linarith [mono (U := C) (by omega), mono (U := V) (by omega)]

end Gauge
end SteinbergForms.Filling
