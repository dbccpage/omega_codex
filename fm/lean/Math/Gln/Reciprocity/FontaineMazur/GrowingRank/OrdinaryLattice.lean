import Gln.Reciprocity.FontaineMazur.GrowingRank.LatticeApproximation
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Reduction
import Gln.Reciprocity.FontaineMazur.Ground.Product.LatticesInProducts

noncomputable section

open Filter Topology NumberField IsDedekindDomain MetricLattice Set FontaineMazurTheory.Format
open Fintype (card)

namespace FontaineMazurTheory

theorem Format.exists_least_in_closure {X : Type} [Lattice X] [MetricLattice X] {s : Set X} {a b : X} (complete : IsComplete (Icc a b))
    (inside : s ⊆ Icc a b) (ne : s.Nonempty) (inf : InfClosed s) : ∃ Y ∈ closure s, ∀ Z ∈ s, Y ≤ Z := by
  have bdd : BddBelow (val '' s) := ⟨val a, forall_mem_image.2 fun _ h => val_mono (inside h).1⟩
  obtain ⟨u, anti, lim, mem⟩ := exists_seq_tendsto_sInf (ne.image _) bdd
  choose Z mem eq using mem
  obtain rfl := funext eq
  have least {Y} (h : Y ∈ s) := csInf_le bdd (mem_image_of_mem val h)
  obtain ⟨Y, -, hY⟩ := cauchySeq_tendsto_of_isComplete complete (fun n => inside (mem n)) <|
    cauchySeq_of_le_tendsto_0' (fun n => 2 * (val (Z n) - sInf (val '' s))) (fun n m le => by
      linarith [MetricLattice.dist_eq (Z n) (Z m), ValuedLattice.val_sup_add_val_inf (Z n) (Z m),
        least (inf (mem n) (mem m)), show val (Z m) ≤ val (Z n) from anti le])
      (by simpa using (tendsto_sub_nhds_zero_iff.2 lim).const_mul 2)
  refine ⟨Y, mem_closure_of_tendsto hY (.of_forall mem), fun W hW => inf_eq_left.1 (eq_of_le_of_val_le inf_le_left ?_)⟩
  rw [tendsto_nhds_unique ((continuous_val.tendsto _).comp hY) lim]
  exact ge_of_tendsto' ((continuous_val.tendsto _).comp (hY.inf_nhds tendsto_const_nhds)) fun n => least (inf (mem n) hW)

variable {F : Type} [Field F] [NumberField F] {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {V : FieldDepths P F}
  (Φ : Formats G V) {α β : ℝ → Type} [∀ h, Fintype (α h)] [∀ h, Fintype (β h)] (p : ∀ h, Placement (α h))
  (q : ∀ h, Placement (β h)) {𝔭 : HeightOneSpectrum (𝓞 F)} {L L' B B' : ∀ h, Submodule (𝓞 F) (α h → 𝓞 F)} {Z Z' : G.Lat}
  {U U' : ∀ h, Submodule F (α h → F)} {d : ℝ} {n : ℝ → ℕ}

variable (𝔭 L) in
def Format.length (h : ℝ) : ℝ := 𝔭.normalizedLogNorm * colength (L h) / (card (α h) * h)

namespace Formats

theorem eventually_length_le (le : ∀ᶠ h in atTop, colength (L h) ≤ colength (L' h) + n h * card (α h)) :
    ∀ᶠ h in Φ.filter, length 𝔭 L h ≤ length 𝔭 L' h + 𝔭.normalizedLogNorm * (n h / h) := Φ.le_atTop <| by
  have := 𝔭.normalizedLogNorm_pos
  filter_upwards [le, eventually_gt_atTop 0] with h le pos
  obtain zero | ne := eq_or_ne (card (α h)) 0
  · simp only [length, zero, Nat.cast_zero, zero_mul, div_zero]; positivity
  grw [length, length, le]
  exact le_of_eq (by push_cast; field_simp)

theorem eventually_length_anti (hL : Bounded 𝔭 L) (le : ∀ᶠ h in atTop, L h ≤ L' h) :
    ∀ᶠ h in Φ.filter, length 𝔭 L' h ≤ length 𝔭 L h := by
  simpa using Φ.eventually_length_le (𝔭 := 𝔭) (L := L') (L' := L) (n := 0)
    ((hL.choose_spec.and le).mono fun _ h => le_add_right (h.1.colength_anti h.2))

theorem eventually_length_modular (hL : Bounded 𝔭 L) (hL' : Bounded 𝔭 L') :
    ∀ᶠ h in Φ.filter, length 𝔭 (L ⊔ L') h + length 𝔭 (L ⊓ L') h = length 𝔭 L h + length 𝔭 L' h :=
  ((hL.inf hL').choose_spec.filter_mono Φ.le_atTop).mono fun _ h => by
    simp only [length, ← add_div, ← mul_add, ← Nat.cast_add, Pi.sup_apply, Pi.inf_apply,
      Above.colength_sup_add_inf (h.trans inf_le_left) (h.trans inf_le_right)]

theorem val_sub_eq (hU : Moderate U) {a : ℝ} (lim : Tendsto (fun h => (Module.finrank F (U h) / card (α h) : ℝ)) atTop (𝓝 a)) :
    val (Φ.sub p U) = a := tendsto_nhds_unique ((Φ.isLimit p).tendsto_val hU) (lim.mono_left Φ.le_atTop)

@[simp] theorem sub_bot : Φ.sub p ⊥ = ⊥ := Eq.symm <| eq_of_le_of_val_le bot_le <| le_of_eq <|
  Φ.val_sub_eq p .bot (tendsto_const_nhds.congr fun h => by rw [Pi.bot_apply]; simp)

@[simp] theorem sub_top : Φ.sub p ⊤ = ⊤ := eq_of_le_of_val_le le_top <| ge_of_eq <|
  Φ.val_sub_eq p .top (tendsto_const_nhds.congr fun h => by have := (p h).nonempty; rw [Pi.top_apply]; simp)

theorem sub_mono (hU : Moderate U) (hU' : Moderate U') (le : ∀ᶠ h in atTop, U h ≤ U' h) : Φ.sub p U ≤ Φ.sub p U' := by
  refine inf_eq_left.1 (eq_of_le_of_val_le inf_le_left (le_of_eq ?_))
  rw [← (Φ.isLimit p).inf hU hU']
  exact tendsto_nhds_unique_of_eventuallyEq ((Φ.isLimit p).tendsto_val hU) ((Φ.isLimit p).tendsto_val (hU.inf hU'))
    ((le.filter_mono Φ.le_atTop).mono fun h le => by beta_reduce; rw [Pi.inf_apply, inf_eq_left.2 le])

theorem sub_finset_inf {J : Type*} (s : Finset J) {U : J → ∀ h, Submodule F (α h → F)} (h : ∀ j, Moderate (U j)) :
    Φ.sub p (s.inf U) = s.inf fun j => Φ.sub p (U j) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s _ ih => rw [Finset.inf_cons, Finset.inf_cons, (Φ.isLimit p).inf (h j) (.finset_inf s h), ih]

variable (𝔭) in
inductive Basic : (∀ h, Submodule (𝓞 F) (α h → 𝓞 F)) → G.Lat → Prop
  | red {U : _} {d : ℝ} : Moderate U → 0 ≤ d → Basic (fun h => reduce 𝔭 ⌊d * h⌋₊ (U h)) ((Φ.sub p U).red (d • V 𝔭))
  | inf {B B' : _} {Z Z' : G.Lat} : Basic B Z → Basic B' Z' → Basic (B ⊓ B') (Z ⊓ Z')

section
variable {Φ p}

theorem Basic.tendsto (h : Basic Φ p 𝔭 B Z) : Tendsto (length 𝔭 B) Φ.filter (𝓝 (-val Z)) := by
  obtain ⟨J, _, _, U, d, hU, hd, rfl, glb⟩ : ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (U : J → ∀ h, Submodule F (α h → F))
      (d : J → ℝ), (∀ j, Moderate (U j)) ∧ 0 ≤ d ∧ B = (fun h => ⨅ j, reduce 𝔭 ⌊d j * h⌋₊ (U j h)) ∧
      ∀ Y, Y ≤ Z ↔ ∀ j, Y ≤ (Φ.sub p (U j)).red (d j • V 𝔭) := by
    induction h with
    | red hU hd => exact ⟨Unit, inferInstance, inferInstance, _, _, fun _ => hU, fun _ => hd, by simp, by simp⟩
    | inf _ _ ih ih' =>
      obtain ⟨J, _, _, U, d, hU, hd, rfl, glb⟩ := ih
      obtain ⟨J', _, _, U', d', hU', hd', rfl, glb'⟩ := ih'
      exact ⟨J ⊕ J', inferInstance, inferInstance, Sum.elim U U', Sum.elim d d', Sum.rec hU hU', Sum.rec hd hd',
        funext fun _ => by simp [iInf_sum], by simp [glb, glb']⟩
  have := (Φ.isLimit p).tendsto_colength 𝔭 hU hd
  rwa [eq_of_forall_le_iff (a := Finset.inf' ..) (b := Z) (by simp [glb])] at this

theorem Basic.mono (h : Basic Φ p 𝔭 B Z) (h' : Basic Φ p 𝔭 B' Z') (le : ∀ᶠ h in atTop, B h ≤ B' h) : Z ≤ Z' :=
  inf_eq_left.1 <| eq_of_le_of_val_le inf_le_left <| le_of_eq <| neg_injective <|
    tendsto_nhds_unique_of_eventuallyEq h.tendsto (h.inf h').tendsto
      ((le.filter_mono Φ.le_atTop).mono fun _ le => by simp [length, le])

end

omit [NumberField F] in
theorem reduce_bot {ι : Type} (n : ℕ) : reduce 𝔭 n (⊥ : Submodule F (ι → F)) = 𝔭.asIdeal ^ n • ⊤ :=
  sup_eq_right.2 (le_trans (b := ⊥) (fun x hx => by simpa [mem_points, funext_iff] using hx) bot_le)

theorem basic_top : Basic Φ p 𝔭 ⊤ G.o := by
  simpa [Bundle.Sub.red, reduce, Pi.top_def, Ideal.map_top] using Basic.red (Φ := Φ) (p := p) (𝔭 := 𝔭) .bot le_rfl

variable (𝔭 L) in
def outer : Set G.Lat := {Z | ∃ B, Basic Φ p 𝔭 B Z ∧ ∀ᶠ h in atTop, L h ≤ B h}

variable (𝔭 L) in
def lat : G.Lat := @Classical.epsilon _ ⟨G.o⟩ fun Y => Y ∈ closure (outer Φ p 𝔭 L) ∧ ∀ Z ∈ outer Φ p 𝔭 L, Y ≤ Z

theorem lat_spec (hL : Bounded 𝔭 L) : Φ.lat p 𝔭 L ∈ closure (outer Φ p 𝔭 L) ∧ ∀ Z ∈ outer Φ p 𝔭 L, Φ.lat p 𝔭 L ≤ Z := by
  obtain ⟨d, hL, pos⟩ := (hL.eventually.and (eventually_ge_atTop 0)).exists
  exact Classical.epsilon_spec <| exists_least_in_closure (s := outer Φ p 𝔭 L) (Bundle.Lat.isComplete_Icc _ _)
    (fun Z ⟨B, hB, le⟩ => ⟨(Basic.red .bot pos).mono hB ((hL.and le).mono fun _ h => (reduce_bot _).trans_le (h.1.trans h.2)),
      hB.mono (Φ.basic_top p) (.of_forall fun _ => le_top)⟩) ⟨_, _, Φ.basic_top p, .of_forall fun _ => le_top⟩
    fun _ ⟨_, h, le⟩ _ ⟨_, h', le'⟩ => ⟨_, h.inf h', (le.and le').mono fun _ h => le_inf h.1 h.2⟩

theorem lat_le_red (hL : Bounded 𝔭 L) (hU : Moderate U) (pos : 0 ≤ d) (le : ∀ᶠ h in atTop, L h ≤ reduce 𝔭 ⌊d * h⌋₊ (U h)) :
    Φ.lat p 𝔭 L ≤ (Φ.sub p U).red (d • V 𝔭) := (Φ.lat_spec p hL).2 _ ⟨_, .red hU pos, le⟩

theorem lat_le_o (hL : Bounded 𝔭 L) : Φ.lat p 𝔭 L ≤ G.o := (Φ.lat_spec p hL).2 _ ⟨_, Φ.basic_top p, .of_forall fun _ => le_top⟩

theorem le_map_lat (hL : Bounded 𝔭 L) {f : G.Lat → G.Lat} (cont : Continuous f) (inf : ∀ Y Z, f (Y ⊓ Z) = f Y ⊓ f Z) {Y}
    (red : ∀ U (d : ℝ), Moderate U → 0 ≤ d → (∀ᶠ h in atTop, L h ≤ reduce 𝔭 ⌊d * h⌋₊ (U h)) → Y ≤ f ((Φ.sub p U).red (d • V 𝔭))) :
    Y ≤ f (Φ.lat p 𝔭 L) := by
  refine closure_minimal (t := f ⁻¹' Ici Y) ?_ (isClosed_Ici.preimage cont) (Φ.lat_spec p hL).1
  rintro Z ⟨B, h, le⟩
  induction h with
  | red hU pos => exact red _ _ hU pos le
  | inf _ _ ih ih' => exact (le_inf (ih (le.mono fun _ h => h.trans inf_le_left)) (ih' (le.mono fun _ h => h.trans inf_le_right))).trans (inf ..).ge

theorem lat_mono (hL : Bounded 𝔭 L) (le : ∀ᶠ h in atTop, L h ≤ L' h) : Φ.lat p 𝔭 L ≤ Φ.lat p 𝔭 L' :=
  Φ.le_map_lat p (hL.mono le) continuous_id (fun _ _ => rfl) fun _ _ hU pos le' => Φ.lat_le_red p hL hU pos ((le.and le').mono fun _ h => h.1.trans h.2)

theorem lat_congr (eq : ∀ᶠ h in atTop, L h = L' h) : Φ.lat p 𝔭 L = Φ.lat p 𝔭 L' := by
  have : outer Φ p 𝔭 L = outer Φ p 𝔭 L' := Set.ext fun _ => exists_congr fun _ => and_congr_right' (eventually_congr (eq.mono fun _ h => h ▸ .rfl))
  rw [lat, this, lat]

theorem lat_reduce (hU : Moderate U) (pos : 0 ≤ d) : Φ.lat p 𝔭 (fun h => reduce 𝔭 ⌊d * h⌋₊ (U h)) = (Φ.sub p U).red (d • V 𝔭) :=
  (Φ.lat_le_red p (bounded_reduce d U) hU pos (.of_forall fun _ => le_rfl)).antisymm <|
    Φ.le_map_lat p (bounded_reduce d U) continuous_id (fun _ _ => rfl) fun _ _ hU' pos' => (Basic.red hU pos).mono (.red hU' pos')

@[simp] theorem lat_top : Φ.lat p 𝔭 ⊤ = G.o := by
  simpa [Bundle.Sub.red, reduce, Pi.top_def, Ideal.map_top] using Φ.lat_reduce p (𝔭 := 𝔭) .bot le_rfl

variable [Narrow α]

theorem tendsto_length (hL : Bounded 𝔭 L) : Tendsto (length 𝔭 L) Φ.filter (𝓝 (-val (Φ.lat p 𝔭 L))) := by
  refine tendsto_order.2 ⟨fun a lt => ?_, fun a lt => ?_⟩
  · obtain ⟨Z, lt, B, hB, le⟩ := mem_closure_iff.1 (Φ.lat_spec p hL).1 _ (isOpen_lt continuous_const continuous_val.neg) lt
    filter_upwards [hB.tendsto.eventually_const_lt lt, Φ.eventually_length_anti hL le] with _ h using h.trans_le
  obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) 𝔭.normalizedLogNorm
  obtain ⟨m, U, hU, near⟩ := hL.exists_flag pos
  obtain ⟨Z, hZ⟩ := Finset.inf_induction (s := .univ) (f := fun j h => reduce 𝔭 ⌊j.1 * ε * h⌋₊ (U j h))
    (p := fun B => ∃ Z, Basic Φ p 𝔭 B Z) ⟨_, Φ.basic_top p⟩
    (fun _ ⟨_, h⟩ _ ⟨_, h'⟩ => ⟨_, h.inf h'⟩) fun j _ => ⟨_, .red (d := j.1 * ε) (hU j) (by positivity)⟩
  have eq : (Finset.univ.inf fun j h => reduce 𝔭 ⌊j.1 * ε * h⌋₊ (U j h)) = fun h => ⨅ j, reduce 𝔭 ⌊j.1 * ε * h⌋₊ (U j h) :=
    funext fun h => by rw [Finset.inf_apply, Finset.inf_univ_eq_iInf]
  rw [eq] at hZ
  have := val_mono ((Φ.lat_spec p hL).2 _ ⟨_, hZ, near.mono fun _ => And.left⟩)
  filter_upwards [Φ.eventually_length_le (𝔭 := 𝔭) (L := L) (L' := fun h => ⨅ j, reduce 𝔭 ⌊j.1 * ε * h⌋₊ (U j h))
    (n := (⌈ε * ·⌉₊)) (near.mono fun _ => And.right),
    (hZ.tendsto.add (((tendsto_nat_ceil_mul_div_atTop pos.le).mono_left Φ.le_atTop).const_mul 𝔭.normalizedLogNorm)).eventually_lt_const
      (u := a) (by linarith)] with _ h using h.trans_lt

theorem lat_inf (hL : Bounded 𝔭 L) (hL' : Bounded 𝔭 L') : Φ.lat p 𝔭 (L ⊓ L') = Φ.lat p 𝔭 L ⊓ Φ.lat p 𝔭 L' := by
  refine eq_of_le_of_val_le (le_inf (Φ.lat_mono p (hL.inf hL') (.of_forall fun _ => inf_le_left))
    (Φ.lat_mono p (hL.inf hL') (.of_forall fun _ => inf_le_right))) ?_
  have := map_mem_closure₂ (f := fun Z Z' : G.Lat => -val Z + -val Z' - -val (Z ⊓ Z')) (by fun_prop) (Φ.lat_spec p hL).1 (Φ.lat_spec p hL').1
    (u := Iic _) fun Z ⟨B, h, le⟩ Z' ⟨B', h', le'⟩ => le_of_tendsto_of_tendsto ((h.tendsto.add h'.tendsto).sub (h.inf h').tendsto)
      (((Φ.tendsto_length p hL).add (Φ.tendsto_length p hL')).sub (Φ.tendsto_length p (hL.inf hL'))) <| by
        filter_upwards [Φ.eventually_length_modular hL hL', Φ.eventually_length_modular (hL.mono le) (hL'.mono le'),
          Φ.eventually_length_anti (L' := B ⊔ B') (hL.sup L') ((le.and le').mono fun _ h => sup_le_sup h.1 h.2)] with _ _ _ _
        linarith
  simpa using this

theorem lat_sup (hL : Bounded 𝔭 L) (hL' : Bounded 𝔭 L') : Φ.lat p 𝔭 (L ⊔ L') = Φ.lat p 𝔭 L ⊔ Φ.lat p 𝔭 L' := by
  refine (eq_of_le_of_val_le (sup_le (Φ.lat_mono p (L' := L ⊔ L') hL (.of_forall fun _ => le_sup_left))
    (Φ.lat_mono p hL' (.of_forall fun _ => le_sup_right))) ?_).symm
  have := tendsto_nhds_unique_of_eventuallyEq ((Φ.tendsto_length p (hL.sup L')).add (Φ.tendsto_length p (hL.inf hL')))
    ((Φ.tendsto_length p hL).add (Φ.tendsto_length p hL')) (Φ.eventually_length_modular hL hL')
  rw [Φ.lat_inf p hL hL'] at this
  linarith [ValuedLattice.val_sup_add_val_inf (Φ.lat p 𝔭 L) (Φ.lat p 𝔭 L')]

theorem lat_eq_of_colength_le (hL : Bounded 𝔭 L) (le : ∀ᶠ h in atTop, L h ≤ L' h) (lim : Tendsto (fun h => n h / h) atTop (𝓝 0))
    (near : ∀ᶠ h in atTop, colength (L h) ≤ colength (L' h) + n h * card (α h)) : Φ.lat p 𝔭 L = Φ.lat p 𝔭 L' :=
  eq_of_le_of_val_le (Φ.lat_mono p hL le) <| by
    simpa using le_of_tendsto_of_tendsto (Φ.tendsto_length p hL)
      ((Φ.tendsto_length p (hL.mono le)).add ((lim.mono_left Φ.le_atTop).const_mul _)) (Φ.eventually_length_le near)

theorem lat_le_of_smul_le (hL : Bounded 𝔭 L) (lim : Tendsto (fun h => n h / h) atTop (𝓝 0))
    (le : ∀ᶠ h in atTop, 𝔭.asIdeal ^ n h • L h ≤ L' h) : Φ.lat p 𝔭 L ≤ Φ.lat p 𝔭 L' :=
  (Φ.lat_eq_of_colength_le p (hL.smul lim) (.of_forall fun _ => Submodule.smul_le_right) lim
    (hL.choose_spec.mono fun _ h => (h.colength_smul _).le)).ge.trans (Φ.lat_mono p (hL.smul lim) le)

omit [NumberField F] in
theorem smul_reduce_le {ι : Type} {k m n : ℕ} (le : n ≤ k + m) (U : Submodule F (ι → F)) :
    𝔭.asIdeal ^ k • reduce 𝔭 m U ≤ reduce 𝔭 n U := by
  rw [reduce, Submodule.smul_sup, ← mul_smul, ← pow_add]
  exact sup_le_sup Submodule.smul_le_right (Above.mono le_rfl le)

theorem lat_le_red_of_tendsto (hL : Bounded 𝔭 L) (hU : Moderate U) (pos : 0 ≤ d) (lim : Tendsto (fun h => n h / h) atTop (𝓝 d))
    (le : ∀ᶠ h in atTop, L h ≤ reduce 𝔭 (n h) (U h)) : Φ.lat p 𝔭 L ≤ (Φ.sub p U).red (d • V 𝔭) := by
  rw [← Φ.lat_reduce p hU pos]
  refine Φ.lat_le_of_smul_le p hL (n := fun h => ⌊d * h⌋₊ - n h) ?_
    (le.mono fun _ h => (smul_mono_right _ h).trans (smul_reduce_le le_tsub_add _))
  have := ((tendsto_nat_floor_mul_div_atTop pos).max lim).sub lim
  rw [max_self, sub_self] at this
  refine this.congr' ((eventually_ge_atTop 0).mono fun h h0 => ?_)
  beta_reduce
  rw [max_div_div_right h0, ← sub_div, ← Nat.cast_max, ← tsub_add_eq_max, Nat.cast_add, add_sub_cancel_right]

theorem lat_smul (hL : Bounded 𝔭 L) (lim : Tendsto (fun h => n h / h) atTop (𝓝 d)) :
    Φ.lat p 𝔭 (fun h => 𝔭.asIdeal ^ n h • L h) = -(d • V 𝔭) +ᵥ Φ.lat p 𝔭 L := by
  have pos : 0 ≤ d := ge_of_tendsto lim ((eventually_ge_atTop 0).mono fun _ _ => by positivity)
  refine eq_of_le_of_val_le (Φ.le_map_lat p hL (f := (-(d • V 𝔭) +ᵥ ·)) (by fun_prop) (Bundle.Lat.vadd_inf _) fun U b hU hb le => ?_) ?_
  · refine (le_inf (Φ.lat_le_red_of_tendsto p (hL.smul lim) hU (n := fun h => n h + ⌊b * h⌋₊) (add_nonneg pos hb)
      ((lim.add (tendsto_nat_floor_mul_div_atTop hb)).congr (by simp [add_div]))
      (le.mono fun _ h => (smul_mono_right _ h).trans (smul_reduce_le le_rfl _)))
      (Φ.lat_le_red_of_tendsto p (hL.smul lim) .bot pos lim (.of_forall fun _ => (smul_mono_right _ le_top).trans above_reduce))).trans ?_
    simp only [Bundle.Sub.red, sub_bot, Bundle.Sub.bot_cut, Bundle.Sub.vadd_cut, vadd_vadd, add_smul, neg_add]
    rw [Bundle.Sub.cut_inf _ _ (by gcongr; simpa using smul_nonneg hb (V.nonneg 𝔭))]
    exact Bundle.Sub.cut_mono le_rfl inf_le_right le_rfl
  have := le_of_tendsto_of_tendsto (Φ.tendsto_length p (hL.smul lim))
    ((Φ.tendsto_length p hL).add ((lim.mono_left Φ.le_atTop).const_mul _))
    (Φ.eventually_length_le (hL.choose_spec.mono fun _ h => (h.colength_smul _).le))
  rw [Bundle.Lat.val_vadd, G.dim_eq, show size (-(d • V 𝔭)) = -(d * 𝔭.normalizedLogNorm) by simp [V.size_eq]]
  linarith

end Formats

end FontaineMazurTheory
