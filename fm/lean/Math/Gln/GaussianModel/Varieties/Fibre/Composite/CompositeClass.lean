import Gln.GaussianModel.Varieties.Fibre.Composite.CompositeCycle
import Gln.GaussianModel.Varieties.Fibre.Generic.JetUnits
import Gln.GaussianModel.Cohomology.Lifting.DeFinetti.TestValues

noncomputable section
namespace GaussianVarieties.Fibre.Generic
open Filter Topology RamanujanBound Contract GaussianCohomology GaussianFoundations.Laurent Weil CategoryTheory MonoidalCategory
open CartesianMonoidalCategory hiding lift
open CartesianMonoidalCategory renaming lift → couple

variable {A F R α β : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R]
  [IsHard (lin R)] [AlgClosed R] [Fintype α] [Fintype β] (γ : Germs F R) {X X' Y : Obj}

set_option backward.isDefEq.respectTransparency false in
theorem models_ideal {S} {X : Variety A} [e : Embedded X S] [Jets.Base X] {a u} (J : _ → Ideal X.A) [X.Homog (J u)] (O : e.GoodFrom X.O (a • e.unit u))
    (good : e.GoodFrom (X.O.sub (J u)) (a • e.unit u)) (sat : ∀ r ≠ (0 : A), ∀ f, r • f ∈ J u → f ∈ J u) : (Ord.ideal J).Models a u ((X.O.sub (J u)).twist (a • e.unit u)) :=
  ⟨⟨.pi fun _ => (J u).subtype, fun h => Variety.Mod.mem_pi.2 fun _ => h⟩, ⟨inferInstance, fun v => Variety.Mod.good_twist.2 (by simpa only [zero_add, add_comm] using good v),
    fun c m n z => Subtype.ext ((nice_line O).flat c m n congr($z.1))⟩, fun _ _ h => Subtype.ext (congrFun h ()),
    fun _ f _ => ⟨fun h => ⟨⟨f (), h⟩, rfl⟩, fun ⟨m, h⟩ => h ▸ m.2⟩, fun _ _ _ _ n => sat _ n _⟩

theorem isUnit_line {S} (Y) [Embedded Y S] (a) : IsUnit (Λ.line Y γ (S.round a)) :=
  have ⟨_, h⟩ := isNilpotent_of_lim (Germs.LimCl.one.sub (γ.limCl_line Y a)) fun _ => nilpotent_twist _
  sub_sub_cancel 1 (Λ.line Y γ _) ▸ IsNilpotent.isUnit_one_sub ⟨_, h⟩

set_option backward.isDefEq.respectTransparency false in
theorem exists_bundles [X.Moving] [mov : Y.Moving] [Nonempty Y.S.ι] (j : X ⟶ Y) [j.map.IsClosedImmersion] {k} (dim : Y.dim = X.dim + k) :
    ∃ n u, IsUnit u ∧ u * Λ.push j.map 1 ∈ Submodule.span ℝ {y | ∃ c ≤ n, ∃ P : Subbundle Y.var 1 c, P.Has γ y} := by
  obtain ⟨C, good⟩ := exists_good j.map.imageIdeal 1
  obtain ⟨a, room, long, word, big⟩ := ((eventually_roomy Y.var).and ((eventually_summand Y.var).and ((eventually_summand_word Y.var).and (eventually_ge_atTop C)))).exists
  obtain ⟨l, long⟩ := long.exists
  let V := ⨆ n, Submodule.span ℝ {y | ∃ c ≤ n, ∃ P : Subbundle Y.var 1 c, P.Has γ y}
  have pos (k : Y.S.ι) : 0 < (1 : Y.S.ι → ℕ) k := one_pos
  have key (l : ℕ) {E : Contract.Ord Y.var} {y : Λ Y.var γ} (h : Has E 1 a γ y)
      (s : ∃ c, ∀ n > 0, ((List.replicate l (2 * a)).foldr (fun d E => E.omega d) E).Summand (n • 1) (c + a)) : (unitLineBundle _ 1 γ (2 * a) * jetClass _ γ 1) ^ l * y ∈ V := by
    induction l generalizing E y with
    | zero =>
      obtain ⟨P, h, -⟩ := h.exists_subbundle mov.out pos room s.choose_spec le_add_self
      rw [pow_zero, one_mul]; exact Submodule.mem_iSup_of_mem _ (Submodule.subset_span ⟨_, le_rfl, P, h⟩)
    | succ l ih =>
      rw [List.replicate_succ', List.foldr_append] at s
      convert sub_mem (V.smul_mem (E.hilbert (γ.filter.map γ.n) 1 (2 * a)) (ih (has_unit mov.out pos room)
        ((word (.replicate l (2 * a)) (by simp)).imp fun _ h _ p => h _ fun k => mul_pos p (pos k)))) (ih (h.omega mov.out pos room le_rfl) s) using 1
      simp only [Algebra.smul_def]; ring
  have {c : ℝ} (le : c ≤ 1) : (unitLineBundle _ 1 γ (2 * a) * jetClass _ γ 1) ^ l * Weil.power j.map.imageIdeal γ c ∈ V := by
    have M (n : ℕ) (p : 0 < n) := models_ideal (a := a) (u := n • 1) (fun u : _ → ℕ => j.map.imageIdeal ^ ⌈c * u (Classical.arbitrary _)⌉₊) (room.line fun k => mul_pos p (pos k))
      (fun v => by rw [← Class.unit_nsmul, ← Class.unit_add]; simpa using! good c le n p (intCastVector₂ (a • n • 1 + v)) fun k => Nat.cast_le.2 (by simp; nlinarith))
      fun r n f => (Submodule.smul_mem_iff' _ (Units.mk0 r n)).1
    exact key l (has_of_lift mov.out pos (⟨_, M · ·⟩) (lim_power _ γ c) fun i => ⟨_, M _ (γ.pos i), by rw [lift_twist, lift_self]; simp [Ord.ideal]⟩)
      ((long _ (List.length_replicate (a := 2 * a)) (by simp)).imp fun _ h n p => h _ (fun k => mul_pos p (pos k)) _ _ (M n p))
  obtain ⟨p, cont, zero, eq⟩ := power_eq γ j dim.symm
  let U := V.comap (.mulLeft ℝ ((unitLineBundle _ 1 γ (2 * a) * jetClass _ γ 1) ^ l))
  have : p 0 ∈ U := U.closed_of_finiteDimensional.closure_subset (map_mem_closure (s := .Ioc 0 1) cont (by simp) fun c m => (U.smul_mem_iff (pow_pos m.1 k).ne').1 <|
    (U.sub_mem_iff_right (x := 1) ((lim_power j.map.imageIdeal γ 0).unique .one (fun _ => ord_top (by simp)) ▸ this zero_le_one)).1 (eq c m.1 ▸ this m.2))
  obtain ⟨n, h⟩ := (Submodule.mem_iSup_of_directed _ (Monotone.directed_le fun _ _ l => Submodule.span_mono fun _ => .imp fun _ => .imp_left (le_trans · l))).1
    (zero ▸ U.smul_mem _ this : Λ.push j.map 1 ∈ U)
  exact ⟨n, _, .pow _ (.mul (by simpa using (isNilpotent_beam_sub_one Y.var 1 γ (2 * a)).isUnit_add_one)
    (isUnit_of_mul_isUnit_right (by simpa only [sub_add_cancel, Algebra.smul_def] using (unipotent_jetClass Y.var γ mov.out pos).isUnit_add_one))), h⟩

def compose {C : Type*} [Category C] [CartesianMonoidalCategory C] {k} [Field k] (T : Theory k C) {X X' E : C} (b : T.A (E ⊗ E)) (u : T.A (X ⊗ E)) (v : T.A (E ⊗ X')) :
    T.A (X ⊗ X') := T.int (T.pull (snd ..) b * T.pull (couple (fst .. ≫ fst ..) (snd .. ≫ fst ..)) u * T.pull (couple (snd .. ≫ snd ..) (fst .. ≫ snd ..)) v)

theorem chi_compose (b u v) (y : (scaled γ).A (X ⊗ X')) : letI T := scaled γ
    T.chi (T.pull (couple (fst (X ⊗ E) (E ⊗ X') ≫ fst ..) (snd .. ≫ snd ..)) y * T.pull (couple (fst .. ≫ snd ..) (snd .. ≫ fst ..)) b * (T.pull (fst ..) u * T.pull (snd ..) v)) =
      T.chi (y * compose T b u v) := by
  have := (normal_scaled γ).chi_iso (X := (X ⊗ X') ⊗ E ⊗ E) (Y := (X ⊗ E) ⊗ E ⊗ X')
    ⟨couple (couple (fst .. ≫ fst ..) (snd .. ≫ fst ..)) (couple (snd .. ≫ snd ..) (fst .. ≫ snd ..)), couple (couple (fst .. ≫ fst ..) (snd .. ≫ snd ..)) (couple (fst .. ≫ snd ..) (snd .. ≫ fst ..)),
      by ext : 2 <;> simp, by ext : 2 <;> simp⟩
  rw [← this _ (by simp only [Obj.dim_tensor]; omega), compose, ← Theory.int_mul, Theory.chi_int]
  generalize scaled γ = T at *; simp [mul_assoc]

variable [IsHard (lin F)] [AlgClosed F] [γ.HasModels] {Z : Variety A} [Embedded Z E.S] [Jets.Base Z] {tw : ℕ → ℤ} {c : ℕ} (B : Chain Z 1 tw c)

variable (X X' Y) in
theorem isMap_assoc : (assoc X.S X'.S Y.S).IsMap (couple (couple (fst X (X' ⊗ Y)) (snd .. ≫ fst ..)) (snd .. ≫ snd ..)).map := by
  have b {V W : Obj} {f : V ⟶ W} {π} (b : IsBlock f π) (i j j') (h : j.1 = j'.1 := by rfl) : f.map.ring ((W.e.system i).val j) = (V.e.system (π i)).val j' := b.val i j j' h
  have k : IsBlock (couple (couple (fst X (X' ⊗ Y)) (snd .. ≫ fst ..)) (snd .. ≫ snd ..)) _ :=
    ((isBlock_fst X (X' ⊗ Y)).lift ((isBlock_snd X _).comp (isBlock_fst X' Y))).lift ((isBlock_snd X _).comp (isBlock_snd X' Y))
  refine ⟨?_, fun g => ?_⟩
  · rintro ⟨i | i | i, j⟩
    exacts [b k (.inl (.inl i)) j j, b k (.inl (.inr i)) j j, b k (.inr i) j j]
  have (a : X.var.G) (b : X'.var.G) (c : Y.var.G) : (a, 0) + (0, b, 0) + (0, 0, c) = (a, b, c) := by simp
  exact this ..

theorem immersion_of (j : X ⊗ X' ⟶ X ⊗ X' ⊗ X ⊗ X') (h : j ≫ (α_ X X' (X ⊗ X')).inv = couple (𝟙 _) (𝟙 _)) : j.map.IsClosedImmersion := by
  have k : (snd X _ ≫ snd X' (X ⊗ X')).map.comp j.map = .id _ := congrArg (·.map) (show j ≫ snd .. ≫ snd .. = 𝟙 _ by simpa using h =≫ snd ..)
  have l (X Y : Obj) : (X ⊗ Y).var.irr ≤ Y.var.irr.map (snd X Y).map.ring := Ideal.mul_le_inf.trans inf_le_right
  have : j.map.Affine := ⟨(Ideal.map_mono ((l ..).trans (Ideal.map_mono (l ..)))).trans (by
    rw [Ideal.map_map, Ideal.map_map]; exact (congr((X ⊗ X').var.irr.map ($k).ring).trans (Ideal.map_id _)).trans_le Ideal.le_radical)⟩
  have : ((α_ X X' (X ⊗ X')).inv.map.comp j.map).IsClosedImmersion := show (j ≫ (α_ X X' (X ⊗ X')).inv).map.IsClosedImmersion from h ▸ inferInstance
  exact immersion_of_comp (α_ X X' (X ⊗ X')).inv.map j.map fun g => ⟨(α_ X X' (X ⊗ X')).hom.map.deg g, congr($((α_ X X' (X ⊗ X')).inv_hom_id).map.deg g)⟩

theorem exists_cycles {S} (Y) [Embedded Y S] : ∃ s : Finset (Λ Y γ), Submodule.span ℝ (SetLike.coe s) = ⊤ ∧ ∃ (κ : s → Type) (_ : ∀ x, Fintype (κ x)) (W : ∀ x, Problem S F (κ x)),
    (∀ x, (W x).Countable) ∧ (∀ x, γ.IsCycle (W x)) ∧ ∀ x, γ.cl Y (W x) = x := by
  obtain ⟨s, sub, top⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (IsNoetherian.noetherian (γ.rational Y))
  choose κ f W c ok cl using fun x : s => sub x.2
  exact ⟨s, top.symm.trans (γ.rational_eq_top Y), κ, f, W, c, ok, cl⟩

theorem exists_exhausts {D E G : Type} (a : Set D) (b : Set E) (c : Set G) : ∃ (J : Type) (l : Filter J) (f g h : _), l.NeBot ∧ Exhausts l f a ∧ Exhausts l g b ∧ Exhausts l h c :=
  ⟨_, atTop ×ˢ atTop ×ˢ atTop, _, _, _, inferInstance, exhausts a tendsto_fst, exhausts b tendsto_snd.fst, exhausts c tendsto_snd.snd⟩

omit [IsHard (lin R)] [AlgClosed R] [IsHard (lin F)] [AlgClosed F] [γ.HasModels] in
theorem eventually_outer (S : Blocks) {S' T : Blocks} {φ : Problem (T.prod S') F β} (cyc : γ.IsCycle φ) {P Q} (apart : Disjoint P Q) (lies : φ.LiesOn Q) (a₁ N : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ {α : Type} [Fintype α] {ψ : Problem (S.prod T) F α} {a₀}, (∀ a ≥ Sum.elim a₀ fun _ => a₁, γ.defect ψ a = 0) → ψ.LiesOn P →
      ∃ b, ∀ a ≥ join T b (d - N) (d - N), γ.defect (ψ.outer φ) a = 0 := by
  obtain ⟨⟨n, h⟩, b, reg⟩ := And.intro (γ.exists_defect_outer (S.prod T) (T.prod S')) cyc.exists_nat
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (a₁ + n + N), tendsto_natCast_atTop_atTop.eventually_ge_atTop (b + n + N)] with d p q α _ ψ a₀ z l
  refine ⟨Sum.elim (a₀ · + n) fun _ => b + n, fun a o => h (b₀ := fun _ => b) apart l lies z reg a fun k => le_trans ?_ (o k)⟩
  rcases k with (k | k) | k | k
  exacts [le_rfl, le_sub_iff_add_le.2 p, le_sub_iff_add_le.2 q, le_rfl]

def widen (v : (scaled γ).A (X ⊗ X')) (x : (scaled γ).A Y) : Λ (X ⊗ X' ⊗ Y).var γ :=
  (scaled γ).pull (couple (fst X (X' ⊗ Y)) (snd .. ≫ fst ..)) v * (scaled γ).pull (snd .. ≫ snd ..) x

omit [IsHard (lin F)] [AlgClosed F] [γ.HasModels] in
theorem compose_widen (b u v) (x : (scaled γ).A Y) : compose (scaled γ) (X := X) (E := E) b u (widen γ (X' := X') v x) = widen γ (compose (scaled γ) b u v) x := by
  suffices ∀ (T : Theory ℝ Obj) b u v (x : T.A Y), compose T (X := X) b u (T.pull (couple (fst E (X' ⊗ Y)) (snd .. ≫ fst ..)) v * T.pull (snd .. ≫ snd ..) x) =
    T.pull (couple (fst X (X' ⊗ Y)) (snd .. ≫ fst ..)) (compose T b u v) * T.pull (snd .. ≫ snd ..) x from this ..
  intro T b u v x
  rw [compose, compose, T.pull_int, mul_comm (T.int _), ← T.int_mul]; congr 1; simp; ring

omit [IsHard (lin F)] [AlgClosed F] [γ.HasModels] in
theorem cl_assoc {V : Obj} {W : Problem (V ⊗ X').S F α} {U : Problem Y.S F β} (h : γ.IsCycle W) (k : γ.IsCycle U) :
    letI P := ((W.map Marked.evens).outer (U.map Marked.odds)).reindex (assoc V.S X'.S Y.S)
    γ.IsCycle P ∧ γ.cl (V ⊗ X' ⊗ Y).var P = widen γ (γ.cl (V ⊗ X').var W) (γ.cl Y.var U) := by
  obtain ⟨⟨p, p'⟩, q, q'⟩ := And.intro (h.cl_copy (V ⊗ X').var evenSites) (k.cl_copy Y.var oddSites)
  have L {S α} (W : Problem S F α) (g) : (W.map (copyAlong g)).LiesOn (.range g) := Set.forall_mem_image.2 fun _ _ _ => lies_copyAlong ..
  have o := p.outer q apart (L _ _) (L _ _)
  refine ⟨o.reindex _, (o.cl_reindex (isMap_assoc V X' Y)).trans ?_⟩
  erw [p.cl_outer (V ⊗ X').var Y.var q apart (L _ _) (L _ _), p', q', Λ.box_def]
  suffices ∀ (T : Theory ℝ Obj) a b, T.pull (couple (couple (fst V (X' ⊗ Y)) (snd .. ≫ fst ..)) (snd .. ≫ snd ..)) (T.pull (fst ..) a * T.pull (snd ..) b) =
    T.pull (couple (fst ..) (snd .. ≫ fst ..)) a * T.pull (snd .. ≫ snd ..) b from this (scaled γ) ..
  simp

omit [IsHard (lin F)] [AlgClosed F] [γ.HasModels] in
theorem eq_of_numbers [X.Moving] [X'.Moving] {u : Λ (X ⊗ X' ⊗ X ⊗ X').var γ} {v w : Λ (X ⊗ X').var γ} (unit : IsUnit u) {s : Finset (Λ (X ⊗ X').var γ)} (top : Submodule.span ℝ (SetLike.coe s) = ⊤)
    (h : ∀ x : s, ∀ᶠ a in atTop, letI y := Λ.line (X ⊗ X' ⊗ X ⊗ X').var γ (Blocks.round _ a) * (u * Λ.push (γ := γ) (couple (fst X X') (couple (snd ..) (𝟙 _))).map 1)
      Λ.chi (y * widen γ v x.1) = Λ.chi (y * widen γ w x.1)) : v = w := by
  obtain ⟨a, h⟩ := (eventually_all.2 h).exists
  let j := couple (fst X X') (couple (snd ..) (𝟙 _))
  replace unit := ((isUnit_line γ _ a).mul unit).map (Λ.pull j.map)
  have (y : Λ _ γ) (v x : Λ (X ⊗ X').var γ) : Λ.chi (y * Λ.push j.map 1 * widen γ v x) = Λ.chi (Λ.pull j.map y * v * x) := by
    have k : Λ.pull j.map (widen γ v x) = v * x := by
      suffices ∀ (T : Theory ℝ Obj) a b, T.pull j (T.pull (couple (fst ..) (snd .. ≫ fst ..)) a * T.pull (snd .. ≫ snd ..) b) = a * b from this (scaled γ) ..
      simp [j]
    rw [mul_comm y, mul_assoc, mul_assoc, ← k, ← map_mul]
    exact Complex.ofReal_injective (by simpa only [pull_toH, ← map_mul, chi_toH, one_mul] using chi_push_mul γ j 1 (toH γ (y * widen γ v x)))
  simp only [← mul_assoc _ u] at h
  have := LinearMap.ext_on (f := Λ.chi.toLinearMap ∘ₗ .mulLeft ℝ _) (g := Λ.chi.toLinearMap ∘ₗ .mulLeft ℝ _) top fun x m => (this ..).symm.trans ((h ⟨x, m⟩).trans (this ..))
  exact unit.mul_left_cancel (sub_eq_zero.1 (Λ.eq_zero_of_dot fun x => by rw [Λ.dot_def, sub_mul, map_sub]; exact sub_eq_zero.2 congr($this x)))

theorem lies_twice (g e : GaussianFoundations.Site ↪ GaussianFoundations.Site) (x : F) : Lies (e '' .range g) (copyAlong e (copyAlong g x)) := DeFinettiTheory.lies_copy e (lies_copyAlong g x)

omit [Fintype α] [Fintype β] in
theorem lies_assoc {S T U} (W : Problem (S.prod T) F α) (V : Problem U F β) :
    ((((W.map Marked.odds).map Marked.evens).outer (V.map Marked.odds)).reindex (assoc S T U)).LiesOn (evenSites '' .range evenSites)ᶜ := by
  have o (x : F) := (lies_copyAlong oddSites x).mono (apart.mono_left (Set.image_subset_range _ (.range evenSites))).subset_compl_left
  rintro _ ⟨_, ⟨_, ⟨_, ⟨w, -, rfl⟩, rfl⟩, _, -, rfl⟩ | ⟨_, ⟨w, -, rfl⟩, _, -, rfl⟩, rfl⟩ p <;> dsimp only [Prod.map, id] <;> split_ifs
  exacts [(lies_twice oddSites evenSites _).mono ((Set.disjoint_image_iff evenSites.injective).2 apart).subset_compl_left, by simpa using o 0, o _, by simpa using o 0]

abbrev twist (d : ℕ) (b : Λ (E ⊗ E).var γ) : Λ (E ⊗ E).var γ := Λ.line (E ⊗ E).var γ ((E ⊗ E).S.round (Sum.elim (fun _ => d) fun _ => d)) * b

omit [IsHard (lin F)] [AlgClosed F] [γ.HasModels] in
set_option maxHeartbeats 800000 in
theorem eventually_numbers {b : Λ (E ⊗ E).var γ} (lim : γ.LimCl (fun _ => chainClass R E.var B) b) {J : Type} {l : Filter J} [l.NeBot] {d n : ℕ} {V' W'} {V : Problem _ F α}
    {W : Problem _ F (α × B.Middle d d)} (v : Exhausts l V' V) (w : Exhausts l W' W) (t : ∀ j, Through R X.var X'.var E.var B (V' j) (W' j)) (cyc : γ.IsCycle W) {N : ℝ}
    (big : (((Four X.S X'.S E.S).width + 2) * (n + c + 2) : ℕ) = N) (z : ∃ a₀, ∀ a ≥ join E.S a₀ (d - N) (d - N), γ.defect V a = 0) {p q} {x y : Λ (X ⊗ X').var γ}
    (box : γ.cl (four X.var X'.var E.var) V = Λ.box p q) (left : γ.cl (X ⊗ X').var W = x) (right : compose (scaled γ) (X := X) (X' := X') (E := E) (twist γ d b) p q = y)
    {u} (span : u ∈ Submodule.span ℝ {y | ∃ c ≤ n, ∃ P : Subbundle (X ⊗ X').var 1 c, P.Has γ y}) :
    ∀ᶠ a in atTop, Λ.chi (Λ.line (X ⊗ X').var γ (Blocks.round _ a) * u * x) = Λ.chi (Λ.line (X ⊗ X').var γ (Blocks.round _ a) * u * y) := by
  induction span using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ a b => exact (a.and b).mono fun _ h => by simp only [mul_add, add_mul, map_add]; rw [h.1, h.2]
  | smul _ _ _ a => exact a.mono fun _ h => by simp only [mul_smul_comm, smul_mul_assoc, map_smul]; rw [h]
  | mem _ h =>
    obtain ⟨m, le, P, has⟩ := h
    subst left right
    refine (chi_through X.var X'.var E.var B γ (fun _ => rfl) has lim v w t cyc (big ▸ by gcongr) z.choose_spec).mono fun a o => o.trans ?_
    rw [box, Λ.box_def]; exact chi_compose γ (X := X) (X' := X') ..

omit [IsHard (lin R)] [AlgClosed R] [IsHard (lin F)] [AlgClosed F] in
variable (R X X' Y) in
theorem exists_through {κ : Type} [Fintype κ] (d) (ψ : Problem (X ⊗ E).S F α) (φ : Problem (E ⊗ X').S F β) (U : Problem Y.S F κ) : ∃ (J : Type) (l : Filter J) (V W : _), l.NeBot ∧
    Exhausts l V (Problem.outer (S := X.S.prod E.S) (T := E.S.prod (X' ⊗ Y).S) (ψ.map Marked.evens) (((φ.map Marked.evens).outer U).reindex (assoc E.S X'.S Y.S))) ∧
    Exhausts l W (((Problem.outer ((B.comp (S := X.S) (S' := X'.S) d d ψ φ).map Marked.evens) U).reindex (assoc X.S X'.S Y.S)).relabel (shuffle ..)) ∧
    ∀ j, Through R X.var (X' ⊗ Y).var E.var B (V j) (W j) := by
  obtain ⟨J, l, _, _, _, n, f, g, h⟩ := exists_exhausts (ψ.map Marked.evens) (φ.map Marked.evens) U
  rw [show (B.comp (S := X.S) (S' := X'.S) d d ψ φ).map Marked.evens = _ from map_comp B (copyAlg Qbar F evenSites)]
  exact ⟨J, l, _, _, n, f.outer ((g.outer h).reindex _), (((f.comp B g).outer h).reindex _).relabel _, fun _ => through_outer R d d X.var X'.var E.var B Y.var _ _ _⟩

theorem cl_three {κ : Type} [Fintype κ] {ψ : Problem (X ⊗ E).S F α} {φ : Problem (E ⊗ X').S F β} {U : Problem Y.S F κ} (a : γ.IsCycle ψ) (b : γ.IsCycle φ) (c : γ.IsCycle U) :
    γ.cl (four X.var (X' ⊗ Y).var E.var) (Problem.outer (S := X.S.prod E.S) (T := E.S.prod (X' ⊗ Y).S) ((ψ.map Marked.evens).map Marked.evens)
      ((((φ.map Marked.odds).map Marked.evens).outer (U.map Marked.odds)).reindex (assoc E.S X'.S Y.S))) =
        Λ.box (γ.cl (X ⊗ E).var ψ) (widen γ (γ.cl (E ⊗ X').var φ) (γ.cl Y.var U)) := by
  obtain ⟨⟨p, p'⟩, r, r'⟩ := And.intro (a.cl_copy (X ⊗ E).var evenSites) (b.cl_copy (E ⊗ X').var oddSites)
  obtain ⟨⟨q, q'⟩, s, s'⟩ := And.intro (p.cl_copy (X ⊗ E).var evenSites) (cl_assoc γ (V := E) (X' := X') (Y := Y) r c)
  rw [← r', ← s', ← p', ← q']
  exact q.cl_outer (X ⊗ E).var (E ⊗ X' ⊗ Y).var s disjoint_compl_right (Set.forall_mem_image.2 (Set.forall_mem_image.2 fun _ _ _ => lies_twice ..)) (lies_assoc φ U)

set_option maxHeartbeats 800000 in
theorem eventually_cl_comp [X.Moving] [X'.Moving] [Nonempty X.S.ι] {b : Λ (E ⊗ E).var γ} (lim : γ.LimCl (fun _ => chainClass R E.var B) b) {φ : Problem (E ⊗ X').S F β} (cyc : γ.IsCycle φ) (a₁ : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ {α : Type} [Fintype α] {ψ : Problem (X ⊗ E).S F α} {a₀ : X.S.ι → ℝ}, (∀ a ≥ Sum.elim a₀ fun _ => a₁, γ.defect ψ a = 0) →
      letI W := B.comp (S := X.S) (S' := X'.S) d d (ψ.map Marked.evens) (φ.map Marked.odds)
      γ.IsCycle W ∧ γ.cl (X ⊗ X').var W =
        compose (scaled γ) (X := X) (X' := X') (E := E) (twist γ d b) (γ.cl (X ⊗ E).var ψ) (γ.cl (E ⊗ X').var φ) := by
  let j : X ⊗ X' ⟶ X ⊗ X' ⊗ X ⊗ X' := couple (fst ..) (couple (snd ..) (𝟙 _))
  have : j.map.IsClosedImmersion := immersion_of j (by ext : 2 <;> simp [j])
  have : Nonempty (X ⊗ X' ⊗ X ⊗ X').S.ι := .map Sum.inl ‹_›
  obtain ⟨n, u, unit, span⟩ := exists_bundles γ j (k := (X ⊗ X').dim) (by simp only [Obj.dim_tensor, add_assoc])
  obtain ⟨s, top, κ, _, U, -, ok, cl⟩ := exists_cycles γ (X ⊗ X').var
  have L {S α} (W : Problem S F α) (g) : (W.map (copyAlong g)).LiesOn (.range g) := Set.forall_mem_image.2 fun _ _ _ => lies_copyAlong ..
  obtain ⟨r, r'⟩ := cyc.cl_copy (E ⊗ X').var oddSites
  have box (x) := cl_assoc γ (V := E) (X' := X') (Y := X ⊗ X') (W := φ.map Marked.odds) r (ok x)
  obtain ⟨N, cycle⟩ := exists_isCycle_comp X.S X'.S B γ fun _ => rfl
  filter_upwards [eventually_outer γ X.S r apart (L φ oddSites) a₁ N, eventually_all.2 fun x : s =>
    eventually_outer γ X.S (box x).1 disjoint_compl_right (lies_assoc φ (U x)) a₁ (((Four X.S (X' ⊗ X ⊗ X').S E.S).width + 2) * (n + c + 2) : ℕ)] with d first reg α _ ψ a₀ z
  have same (ψ : Problem (X.S.prod E.S) F α) (a) : γ.defect (ψ.map Marked.evens) a = γ.defect ψ a := γ.defect_along evenSites a
  have z' (a) (l) := (same ψ a).trans (z a l)
  have W : γ.IsCycle (B.comp (S := X.S) (S' := X'.S) d d (ψ.map Marked.evens) (φ.map Marked.odds)) := cycle (first z' (L ψ evenSites)).choose_spec
  have lies : ((ψ.map Marked.evens).map Marked.evens).LiesOn (evenSites '' .range evenSites) := Set.forall_mem_image.2 (Set.forall_mem_image.2 fun _ _ _ => lies_twice ..)
  refine ⟨W, eq_of_numbers γ unit top fun x => ?_⟩
  obtain ⟨J, l, _, _, _, f, g, h⟩ := exists_through R X X' (X ⊗ X') B d (ψ.map Marked.evens) (φ.map Marked.odds) ((U x).map Marked.odds)
  have k := cl_assoc γ (V := X) (X' := X') (Y := X ⊗ X') W (ok x)
  have box := cl_three γ (X := X) (X' := X') (Y := X ⊗ X') (eventually_atTop.2 ⟨_, z⟩) cyc (ok x)
  replace reg := reg x (ψ := (ψ.map Marked.evens).map Marked.evens) (a₀ := a₀) (fun a l => (same (ψ.map Marked.evens) a).trans (z' a l)) lies
  rw [← cl x]
  exact eventually_numbers γ B (X := X) (X' := X' ⊗ X ⊗ X') lim f g h (k.1.relabel (shuffle ..)) rfl reg box ((k.1.cl_relabel ..).trans k.2) (compose_widen ..) span

end GaussianVarieties.Fibre.Generic
