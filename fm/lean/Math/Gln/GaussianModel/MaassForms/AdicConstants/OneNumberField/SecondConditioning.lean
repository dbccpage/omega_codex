import Gln.GaussianModel.MaassForms.AdicConstants.OneNumberField.Defs
import Gln.GaussianModel.Foundations.Motives.Readings.Splitting.Main

noncomputable section
namespace Maass.First
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Split GaussianFoundations.TestsBoundedBy Filter Equiv
variable {L L' : Lin} [World L] [World L']

def Tame (f : End L) : Prop := ∃ (I : Finset Site) (D : L.Div), (On I).HasMap f ∧ Size f D

variable (L L') in
structure Carry extends DivHom L L' where
  op : End L → End L'
  one : op 1 = 1
  add {f g} : Tame f → Tame g → op (f + g) = op f + op g
  mul {f g} : Tame f → Tame g → op (f * g) = op f * op g
  size {f D} : Tame f → Size f D → Size (op f) (div D)
  perm {f f'} (g) : Tame f → perm g f.graph = f'.graph → perm g (op f).graph = (op f').graph

def Carry.ofExt (φ : Ext L L') : Carry L L' where
  toDivHom := ⟨φ.div, φ.div_inf, φ.divisorDegree_div⟩
  op := φ.onEnd Unit
  one := map_one _
  add _ _ := map_add ..
  mul _ _ := map_mul ..
  size _ := size_ext φ
  perm g _ e := by rw [Hom.onEnd_apply, ← Hom.map_graph, ← φ.map_perm, e, Hom.map_graph]; rfl

variable {τ : Scale} {K : Type} [Field K] [NumberField K] (𝓦 : Wide τ K L) {ι : τ → Type} (R : Chart ι) {a : ∀ i, Matrix (ι i) (ι i) K}

theorem size_act {D} (h : Adic.Admissible a) (s : Adic.SizeLe a D) : Size (𝓦.act (R.kernel a)) (Finsupp.linearCombination ℝ 𝓦.div D) :=
  size_iff.2 ⟨𝓦.bdl_graph R h, (𝓦.deg_graph R h s).ge⟩

theorem tame_act (h : Adic.Admissible a) : Tame (𝓦.act (R.kernel a)) :=
  let ⟨D, k⟩ := h
  ⟨_, _, 𝓦.on_act R h, size_act 𝓦 R (D := D) h fun v _ l => k.mono fun _ h x y => (h v x y).trans (by gcongr)⟩

def Carry.wide (C : Carry L L') : Wide τ K L' where
  act k := C.op (𝓦.act k)
  act_unit := by rw [𝓦.act_unit, C.one]
  act_congr R _ _ a b e := by rw [𝓦.act_congr R a b e]
  act_add R _ _ a b := by rw [𝓦.act_add R a b, C.add (tame_act 𝓦 R a) (tame_act 𝓦 R b)]
  act_mul R _ _ a b := by rw [𝓦.act_mul R a b, C.mul (tame_act 𝓦 R a) (tame_act 𝓦 R b)]
  act_tens R R' d _ _ a b := by rw [𝓦.act_tens R R' d a b, C.mul (tame_act 𝓦 R a) (tame_act 𝓦 R' b)]
  perm_act R g _ a := C.perm g (tame_act 𝓦 R a) (𝓦.perm_act R g a)
  div v := C.div (𝓦.div v)
  div_nonneg v := inf_eq_left.1 (by simpa [𝓦.div_nonneg] using (C.div_inf 0 (𝓦.div v)).symm)
  unit := 𝓦.unit
  unit_pos := 𝓦.unit_pos
  divisorDegree_div v := (C.divisorDegree_div _).trans (𝓦.divisorDegree_div v)
  div_inf h := by rw [← C.div_inf, 𝓦.div_inf h, map_zero]
  bdl_graph R _ a := let ⟨_, _, _, s⟩ := tame_act 𝓦 R a; (C.size (tame_act 𝓦 R a) s).bundle_graph₃
  deg_graph R _ _ a s := by
    simpa [Finsupp.apply_linearCombination, Function.comp_def, deg_top] using (C.size (tame_act 𝓦 R a) (size_act 𝓦 R a s)).deg_eq

theorem nonempty_carry {gen : Set ℕ → Set (End L)} {tests} (T : Transfer gen tests L') (v : ℕ ↪ Site) (mem : ∀ S f, (On (v '' S)).HasMap f → f ∈ gen S) :
    Nonempty (Carry L L') := by
  have (I : Finset Site) : ∃ g : Placement → Perm Site, ∀ᶠ p in apart, ∀ s ∈ I, g p s = v (p s) :=
    (skolem (P := fun (p : Placement) (g : Perm Site) => ∀ s ∈ I, g s = v (p s))).1
      ((eventually_injOn I).mono fun p i => Site.exists_extend I.countable_toSet (v.injective.comp_injOn i))
  choose g e using this
  let a I (f : End L) p := (perm (g I p)).onMap f
  have eq {I : Finset Site} {f : End L} {g h} (o : (On I).HasMap f) (e : ∀ s ∈ I, g s = h s) : (perm g).onMap f = (perm h).onMap f :=
    Lin.Map.graph_injective (by simpa using On.congr o e)
  have lies {I : Finset Site} {f} (o : (On I).HasMap f) : Lies gen I (a I f) :=
    ⟨(e I).mono fun p e => mem _ _ (by simpa [a, Class.HasMap, Set.image_image, Set.image_congr e] using On.image o (g I p)), fun {σ} h => by
      filter_upwards [e I, (tendsto_place σ).eventually (e I)] with p x y using eq o fun s m => by simp [x s m, y s m, h s m]⟩
  have size {f : End L} {D} (g) (s : Size f D) : Size ((perm g).onMap f) D := by
    rw [size_iff, ← Hom.map_graph, deg, Invariant.vol_perm, Invariant.ht_perm _ s.bundle_graph₃]; exact (size_iff.1 s).imp_left (Invariant.bdl_perm g)
  have (f : End L) : ∃ F, ∀ {I : Finset Site} {D}, (On I).HasMap f → Size f D → T.To (a I f) F ∧ Size F (T.div D) := by
    by_cases h : Tame f; swap; exact ⟨0, fun o s => (h ⟨_, _, o, s⟩).elim⟩
    obtain ⟨I, D, o, s⟩ := h
    obtain ⟨F, t, -⟩ := T.exists_to (lies o) fun _ => size _ s
    refine ⟨F, fun {J _} o' s => ?_⟩
    obtain ⟨F', t', -, s⟩ := T.exists_to (lies o') fun _ => size _ s
    refine T.eq t' t ?_ ▸ ⟨t', s⟩
    filter_upwards [e I, e J, e (I ∪ J)] with p x y z
    exact (eq (h := g (I ∪ J) p) o' (by simp +contextual [y, z])).trans (eq o (by simp +contextual [x, z]))
  choose op t z using this
  have both {f f' : End L} : Tame f → Tame f' → ∃ (I : Finset Site) (D : _), (On I).HasMap f ∧ (On I).HasMap f' ∧ Size f D ∧ Size f' D :=
    fun ⟨I, D, o, s⟩ ⟨J, E, o', s'⟩ => ⟨I ∪ J, D ⊔ E, On.mono o (by simp), On.mono o' (by simp), s.mono (fun _ => le_rfl) fun _ => le_sup_left, s'.mono (fun _ => le_rfl) fun _ => le_sup_right⟩
  refine ⟨T.toDivHom, op, T.eq (t 1 (I := ∅) (D := 0) .one (.one (by simp))) T.one (by simp [a]), fun x y => ?_, fun x y => ?_,
    fun ⟨_, _, o, _⟩ => z _ o, fun {f f'} σ ⟨I, D, o, s⟩ k => ?_⟩
  · obtain ⟨I, D, o, o', s, s'⟩ := both x y
    exact eq_add_of_sub_eq (T.eq (T.sub (t _ (o.add o') (s.add s')) (t _ o' s')) (t _ o s) (by simp [a]))
  · obtain ⟨I, D, o, o', s, s'⟩ := both x y
    exact T.eq (t _ (D := D + D) (o.comp o') (.mul (by simpa using s.add_const D) s')) (T.mul (t _ o s) (t _ o' s')) (.of_forall fun _ => Hom.onMap_comp _)
  obtain rfl : (perm σ).onMap f = f' := Lin.Map.graph_injective (by simpa using k)
  refine T.perm_eq (lies o) (fun _ => size _ s) (t _ o s) (t _ (I := I.image σ) (by simpa [Class.HasMap] using On.image o σ) (size σ s)) ?_
  filter_upwards [e (I.image σ), (tendsto_place σ).eventually (e I)] with p x y
  refine (eq (h := g (I.image σ) p * σ) o fun s m => (y s m).trans (x _ (Finset.mem_image_of_mem σ m)).symm).trans (Lin.Map.graph_injective ?_)
  simp only [a, ← Hom.map_graph, perm_mul]

theorem exists_carry (R : ∀ ℓ : {ℓ // 1 < ℓ}, Loose L ℓ ℕ) :
    ∃ (L' : Lin) (_ : World L'), Nonempty (Carry L L') ∧ (Neutral : Class L').HasSwaps ∧ ∀ ℓ > 1, Nonempty (Split.Even L' ℓ) := by
  obtain ⟨e⟩ : Nonempty (({ℓ // 1 < ℓ} ⊕ ℕ) × Site ≃ Site) := Cardinal.eq.1 (by
    rw [← Cardinal.mul_def]; exact Cardinal.mul_eq_right (by simp) (Cardinal.mk_le_aleph0.trans (by simp)) (Cardinal.mk_ne_zero _))
  have s : Site := Classical.arbitrary _
  let u k : Site ↪ Site := ⟨fun s => e (k, s), fun _ => by simp⟩
  let μ k := (move (L := L) (u k)).onEnd Unit
  let P (S : Set ({ℓ // 1 < ℓ} ⊕ ℕ)) (a : End L) := On {s | (e.symm s).1 ∈ S} a.graph
  have o {S} k a (m : k ∈ S) : P S (μ k a) := On.mono (by simpa [μ] using on_move (u k) a.graph : On (.range (u k)) _) 
    (Set.range_subset_iff.2 fun y => show (e.symm (e (k, y))).1 ∈ S by simpa)
  have far {S S' a b} (x : P S a) (y : P S' b) (d : Disjoint S S') : Commute a b := commute_of_indep (On.indep x y (d.preimage fun s => (e.symm s).1))
  let gen (S : Set ℕ) := {x | (∃ ℓ, ∃ a ∈ (R ℓ).gen S, μ (.inl ℓ) a = x) ∨ P (.inr '' S) x}
  have lies a : Lies gen {s} fun p => μ (.inr (p s)) a := ⟨.of_forall fun p => .inr (o _ _ (by simp)), fun h => by simp [h s]⟩
  obtain ⟨L', w, swaps, ⟨T⟩⟩ := exists_transfer (gen := gen) (tests := ⋃ ℓ, (fun a n p => μ (.inl ℓ) (a n p)) '' (R ℓ).testOperatorFamilies)
    (fun _ _ l _ => Or.imp (.imp fun ℓ => .imp fun _ => .imp_left ((R ℓ).mono l ·)) (On.mono · fun _ m => Set.image_mono l m)) (by
      rintro S S' _ _ d (⟨k, a, x, rfl⟩ | x) (⟨l, b, y, rfl⟩ | y)
      · obtain rfl | n := eq_or_ne k l; exacts [((R k).comm d x y).map _, far (o _ _ (Set.mem_singleton _)) (o _ _ (Set.mem_singleton _)) (by simpa)]
      exacts [far (o _ _ (Set.mem_singleton _)) y (by simp), far x (o _ _ (Set.mem_singleton _)) (by simp), far x y (Set.disjoint_image_of_injective Sum.inr_injective d)])
    (Set.countable_iUnion fun _ => (Set.countable_range _).image _) (RingHom.pi fun p => μ (.inr (p s))) lies fun _ _ => size_move _
  exact ⟨L', w, nonempty_carry T ⟨fun n => e (.inr n, s), fun _ => by simp⟩ fun S f o => .inr (On.mono o (Set.image_subset_iff.2 fun n m =>
    ⟨n, m, (congrArg Prod.fst (e.symm_apply_apply (.inr n, s))).symm⟩)), swaps,
    fun ℓ l => Loose.exists_even (R := R ⟨ℓ, l⟩) (T.comap (u (.inl ⟨ℓ, l⟩)) (fun _ a m => .inl ⟨_, a, m, rfl⟩) fun a m => Set.mem_iUnion.2 ⟨_, a, m, rfl⟩)⟩

theorem exists_gaussian [h : Readings.HasRough] [Readings.HasEntropy] (swaps : (Neutral : Class L).HasSwaps) (B : GaussianFoundations.Statement.BitPermutationGraphs L) :
    ∃ (M L' : Lin) (_ : World M) (_ : World L') (_ : Ext L M) (_ : Carry M L') (B : GaussianFoundations.Statement.BitPermutationGraphs L'),
      (∀ ξ, HasKurtosisBound (∫ x, x ^ 4 ∂ProbabilityTheory.gaussianReal 0 1) (B.q ξ)) ∧ (Neutral : Class L').HasSwaps ∧ HasReadings L' := by
  obtain ⟨M, m, φ, k⟩ := exists_loose swaps
  obtain ⟨L', w, ⟨C⟩, swaps, R⟩ := exists_carry fun ℓ => have := Fact.mk ℓ.2; (k ℓ (h.out B ℓ).some).some
  obtain ⟨E⟩ := R 2 one_lt_two
  obtain ⟨B, q⟩ := E.exists_bits
  exact ⟨M, L', m, w, φ, C, B, fun ξ => q ▸ hasKurtosisBound_of_law (E.law_q ξ), swaps, hasReadings fun ℓ l I _ _ =>
    let ⟨u, inj, _⟩ := Site.exists_new I Set.countable_empty; (R ℓ l.out).map (Split.restrict ·.toSitedCharts ⟨u, inj⟩)⟩

end Maass.First
