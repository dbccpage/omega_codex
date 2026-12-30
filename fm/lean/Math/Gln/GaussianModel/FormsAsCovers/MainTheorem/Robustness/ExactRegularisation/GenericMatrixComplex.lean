import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.ConeHilbertPolynomial

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open CategoryTheory Limits Finset RamanujanBound RamanujanBound.Axes RamanujanBound.Descent GenericFibreTheory.Rational Transport Ranks
open FormsAsCovers.Rate (Moves Commutes)
open FormsAsCovers.Rate.Fast (Models exists_models)
open Language.Thick (coh len_coh)
open Tests.Mods (row row_nonneg)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {α β κ Φ : Type} [Fintype α] [Fintype β] [Fintype κ] [Finite Φ] {K : GradedComplex 𝒜 R} {X Y : 𝔸.Mod R} {a e g : G} {M : Moves 𝒜 .univ}

def ons (l : List (Factor M)) (X : 𝔸.Mod R) : 𝔸.Mod R := l.foldr Factor.on X

variable (𝔸 R) in
def ops : List (Factor M) → Operation 𝔸 R
  | [] => .id
  | f :: l => (ops l).comp (.cone 𝔸 (f.nat 𝔸 R))

theorem models_iterate_factors (m : Models 𝔸 K X) : ∀ l : List (Factor M), Models 𝔸 ((ops 𝔸 R l).F.obj K) (ons l X)
  | [] => m
  | f :: l => f.models (models_iterate_factors m l)

theorem commutes_iterate_factors : ∀ l : List (Factor M), Commutes (ons (𝔸 := 𝔸) (R := R) l)
  | [] => ⟨fun _ _ => ⟨.refl _⟩, fun _ _ => ⟨.refl _⟩⟩
  | f :: l => have k {X Y : 𝔸.Mod R} (e : X ≅ Y) : f.on X ≅ f.on Y := ObjectProperty.isoMk _ (f.iso ((isFin _).ι.mapIso e ≪≫ Y.obj.complexIso) ≪≫ (f.iso Y.obj.complexIso).symm)
    ⟨fun V X => ⟨(f.commutes.1 V _).some ≪≫ k ((commutes_iterate_factors l).1 V X).some⟩, fun g X => ⟨(f.commutes.2 g _).some ≪≫ k ((commutes_iterate_factors l).2 g X).some⟩⟩

def Sites.Uses (𝒮 : Sites 𝒜) (E : Φ → Φ → 𝒮.consts) (w : κ → B) (f : Factor 𝒮.toMoves) : Prop := ∃ θ : 𝒮.constsˣ, (∀ i j x, Commute (θ.1.1 * E i j * θ⁻¹.1.1) (𝒮.map x)) ∧
  ∀ j i, ∃ c : κ → 𝒮.consts, (∀ k i j, Commute (E i j).1 (c k)) ∧ θ.1.1 * (∑ k, c k * w k) * θ⁻¹.1.1 = (f.x j i).1

theorem Sites.const_free (𝒮 : Sites 𝒜) (c : 𝒮.consts) : c.1 ∈ 𝒮.free := Subring.subset_closure (.inl c.2)
theorem Sites.center_free (𝒮 : Sites 𝒜) (z : Subring.center B) : z.1 ∈ 𝒮.free := Subring.subset_closure (.inr z.2)

theorem Sites.exists_odd (𝒮 : Sites 𝒜) {ι : Type} [Finite ι] (s : ι → B) (m : ∀ i, s i ∈ 𝒮.free) : ∃ θ : 𝒮.constsˣ, ∀ i x, Commute (θ.1.1 * s i * θ⁻¹.1.1) (𝒮.map x) := by
  let C (θ : 𝒮.constsˣ) := (Subring.centralizer (.range 𝒮.map)).comap (MulSemiringAction.toRingHom _ B (ConjAct.toConjAct (θ.map 𝒮.consts.subtype.toMonoidHom)))
  have mem {θ s} : s ∈ C θ ↔ ∀ x, Commute (θ.1.1 * s * θ⁻¹.1.1) (𝒮.map x) := Set.forall_mem_range.trans (forall_congr' fun _ => eq_comm)
  have key {s} (m : s ∈ 𝒮.free) : ∀ᶠ T : Finset 𝒮.consts in .atTop, ∀ θ, (∀ c ∈ T, c.1 ∈ C θ) → s ∈ C θ := by
    induction m using Subring.closure_induction with
    | mem s m =>
      obtain m | m := m
      · exact (Filter.eventually_ge_atTop {⟨s, m⟩}).mono fun _ l _ h => h _ (singleton_subset_iff.1 l)
      exact .of_forall fun _ θ _ => mem.2 fun x => by rw [← m.comm θ.1.1, mul_assoc, ← Subring.coe_mul]; simpa using m.comm _
    | zero | one => simp
    | add _ _ _ _ a b => exact (a.and b).mono fun _ k θ h => add_mem (k.1 θ h) (k.2 θ h)
    | mul _ _ _ _ a b => exact (a.and b).mono fun _ k θ h => mul_mem (k.1 θ h) (k.2 θ h)
    | neg _ _ a => simpa only [neg_mem_iff] using a
  obtain ⟨T, h⟩ := (Filter.eventually_all.2 (key <| m ·)).exists
  exact (𝒮.odd fun c : T => c.1).imp fun θ k i => mem.1 (h i θ fun c m => mem.2 (k ⟨c, m⟩))

theorem Sites.exists_units (𝒮 : Sites 𝒜) (μ ι : Type) [Fintype μ] [DecidableEq μ] [Nonempty μ] [Finite ι] (s : ι → B) (m : ∀ i, s i ∈ 𝒮.free) :
    ∃ u : Matrix μ μ ℚ →+* 𝒮.consts, ∀ m i, Commute (u m).1 (s i) := by
  obtain ⟨θ, h⟩ := 𝒮.exists_odd s m
  refine ⟨(MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct θ⁻¹)).comp ((𝒮.map.restrict 𝒮.consts 𝒮.consts fun c m => ?_).comp (𝒮.units μ).some), fun m i => ?_⟩
  · obtain ⟨θ, e⟩ := 𝒮.conj (𝒮.zero ⟨c, m⟩); exact e ▸ (θ * (⟨c, m⟩ : 𝒮.consts) * θ⁻¹.1).2
  have inv : θ⁻¹.1.1 * θ.1.1 = 1 := congrArg Subtype.val θ.inv_mul
  have k x : θ⁻¹.1.1 * (θ.1.1 * x) = x := by rw [← mul_assoc, inv, one_mul]
  simpa [commute_iff_eq, ConjAct.units_smul_def, mul_assoc, inv, k] using congr(θ⁻¹.1.1 * $((h i ((𝒮.units μ).some m)).symm.eq) * θ.1.1)

variable [Gauged R]
local notation "ℓ" => Gauged.gauge (R := R)

theorem length_homology_of_models (m : Models 𝔸 K X) (j a) : ln ℓ (⊤ : Submodule R ((K.homology j).obj a)) = len ((coh j X).obj a) := by rw [len_models m, Gauged.eq]; rfl

theorem hasSum_next (X : 𝔸.Mod R) (a) : HasSum (fun j => len ((coh (j + 1) X).obj a)) (row X a) := 
  ((Equiv.addRight (1 : ℤ)).hasSum_iff (f := fun j => len ((coh j X).obj a))).2 (hasSum_row X a)

theorem ker_mul (m : Models 𝔸 K X) {x : β → α → B} (mem : ∀ j i, x j i ∈ 𝒜 e) (τ : B) (j a) : letI c := Fintype.card β * isoError ((coh j X).act (a + e) (a + g) τ)
    kerOf (K.homology j) g (τ * x · ·) a ≤ kerOf (K.homology j) e x a + c ∧ cokerOf (K.homology j) g (τ * x · ·) a ≤ cokerOf (K.homology j) e x a + c := by
  have := short (m.rows j).1
  have p := length_le_length_add_length_ker ℓ (mat (K.homology j) a (a + e) x) (U := (mat (K.homology j) a (a + g) (τ * x · ·)).ker)
    (T := .pi .univ fun _ => ((K.homology j).act (a + e) (a + g) τ).hom.ker) fun v z k _ => .trans (by simp only [blk_apply, map_sum, ← act_act (mem ..) τ _ rfl]) (congrFun z k)
  grw [length_pi_eq_card_mul₂, inf_le_right] at p
  have q := submoduleLength_range_add_ker ℓ ((K.homology j).act (a + e) (a + g) τ).hom; have n := (Fintype.card β).cast_nonneg (α := ℝ)
  rw [isoError_eq, ← length_homology_of_models m, ← length_homology_of_models m, rank_models m, Sub.erank_eq, ← ln, cokerOf, cokerOf, co_range, co_range, kerOf, kerOf, ← q]
  constructor <;> linarith only [p, mul_le_mul_of_nonneg_left (length_mono_of_le ℓ (le_top (a := ((K.homology j).act (a + e) (a + g) τ).hom.range))) n,
    mul_nonneg n (submoduleLength_nonneg ℓ ((K.homology j).act (a + e) (a + g) τ).hom.ker)]

theorem Sites.ker_conj (𝒮 : Sites 𝒜) {N : GrMod 𝒜 (ModuleCat.{0} R)} (fin : Rate.Fast.HasRows N) (θ : 𝒮.constsˣ) {x : β → α → B} (mem : ∀ j i, x j i ∈ 𝒜 g) :
    kerOf N g (fun j i => θ.1.1 * x j i * θ⁻¹.1.1) a ≤ kerOf N g x a := by
  have := short fin
  have inv (θ : 𝒮.constsˣ) a : Function.LeftInverse (N.act a a θ⁻¹.1.1) (N.act a a θ.1.1) := fun v => by rw [act_act (𝒮.zero _), ← Subring.coe_mul]; simp
  refine (length_le_length_add_length_ker ℓ ((N.act a a θ⁻¹.1.1).hom.compLeft α) (T := (mat N a (a + g) x).ker) fun v z => ?_).trans
    (by rw [LinearMap.ker_eq_bot_of_injective (f := LinearMap.compLeft _ _) (inv θ⁻¹ a).injective.comp_left, inf_bot_eq, submoduleLength_bot, add_zero]; rfl)
  refine funext fun k => (inv θ _).injective (.trans (.trans ?_ (congrFun z k)) (map_zero _).symm)
  rw [blk_apply, blk_apply, map_sum]
  exact sum_congr rfl fun i _ => (act_act (mem k i) _ _).trans (act_act (𝒮.zero _) _ _)

variable (𝔸 R) in
theorem Sites.exists_factor (𝒮 : Sites 𝒜) (E : Φ → Φ → 𝒮.consts) (s : Step G) {w : κ → B} {τ} (free : ∀ k, w k ∈ 𝒮.free)
    (narrow : τ ∈ 𝒜 (s.g - g)) (gen : Generates 𝒜 r s.g e ((τ * ·) '' (Set.center B ∩ 𝒜 g)) w) {ε : ℝ} (pos : 0 < ε) :
    ∃ f : Factor 𝒮.toMoves, (f.toStep = s ∧ 𝒮.Uses E w f) ∧ ∀ {x : Arrow _} {n : ℕ}, 0 < n → HasCopies (line 𝒜 0) x.left (n * s.a) → HasCopies (line 𝒜 g) x.right (n * s.b) →
      ∀ (X : 𝔸.Mod R) J a, letI c a := side J (Ordinary.apply [x] X) a + n * s.b * (lossAt (a + g) (a + s.g) τ X + lossAt (a + g) (a + s.g) τ X)
        n * side J (f.on X) a ≤ c a + (r + 1) * (c (a + e) + c (a - e)) + n * ε * (row X a + row X a) := by
  let C := 𝒮.consts ⊓ .centralizer (.range fun p : Φ × Φ => E p.1 p.2)
  have zero (c : C) : c.1 ∈ 𝒜 0 := 𝒮.zero ⟨_, c.2.1⟩
  obtain ⟨c, main⟩ := gen.exists_generic R (Fin s.a) (Fin s.b) C zero (fun μ ι _ _ _ _ s m =>
    let ⟨u, h⟩ := 𝒮.exists_units μ (ι ⊕ Φ × Φ) (Sum.elim s fun p => E p.1 p.2) 
      (Sum.rec (fun i => (m i).elim (fun ⟨k, e⟩ => Set.mem_of_eq_of_mem e.symm (free k)) fun m => 𝒮.const_free ⟨_, m.1⟩) fun _ => 𝒮.const_free _)
    ⟨(𝒮.consts.subtype.comp u).codRestrict C fun m => ⟨(u m).2, Set.forall_mem_range.2 fun p => (h m (.inr p)).symm⟩, fun m i => h m (.inl i)⟩) pos
  have mem j i : ∑ k, c j i k * w k ∈ 𝒜 s.g := sum_mem fun _ _ => zero_add s.g ▸ SetLike.mul_mem_graded (zero _) (gen.mem _)
  obtain ⟨θ, odd⟩ := 𝒮.exists_odd (Sum.elim (fun p : _ × _ => ∑ k, c p.1 p.2 k * w k) fun p : Φ × Φ => E p.1 p.2) 
    (Sum.rec (fun p => 𝒮.free.sum_mem fun k _ => mul_mem (𝒮.const_free ⟨_, (c p.1 p.2 k).2.1⟩) (free k)) fun _ => 𝒮.const_free _)
  refine ⟨⟨s, fun j i => ⟨θ.1.1 * (∑ k, c j i k * w k) * θ⁻¹.1.1, odd (.inl (j, i))⟩⟩,
    ⟨rfl, θ, fun i j => odd (.inr (i, j)), fun j i => ⟨fun k => ⟨_, (c j i k).2.1⟩, fun k p q => (c j i k).2.2 _ ⟨(p, q), rfl⟩, rfl⟩⟩, ?_⟩
  rintro x n n0 ⟨α, _, u, ea⟩ ⟨β, _, v, eb⟩ X J a
  obtain ⟨⟨y, deg, eq⟩, K, m⟩ := And.intro (exists_scalars (𝔸 := 𝔸) (R := R) u v) (exists_models X)
  have total a := (hasSum_side J (Ordinary.apply [x] X) a).add (((hasSum_lossAt (a + g) (a + s.g) τ X).add
    (((Equiv.addRight (1 : ℤ)).hasSum_iff (f := fun j => isoError ((coh j X).act (a + g) (a + s.g) τ))).2 (hasSum_lossAt ..))).mul_left (n * s.b : ℝ))
  refine hasSum_le (fun j => ?_) ((hasSum_side ..).mul_left _) (((total _).add (((total _).add (total _)).mul_left _)).add (((hasSum_row ..).add (hasSum_next ..)).mul_left _))
  simp only [Function.comp_apply, Equiv.coe_addRight]
  by_cases h : j ∈ J; swap
  · have p j a : 0 ≤ isoError ((coh j X).act (a + g) (a + s.g) τ) := add_nonneg (len_nonneg _) (len_nonneg _)
    simp only [Set.indicator_of_notMem h, mul_zero, zero_add]
    have q a : 0 ≤ (n * s.b : ℝ) * _ := mul_nonneg (by positivity) (add_nonneg (p j a) (p (j + 1) a))
    exact add_nonneg (add_nonneg (q _) (mul_nonneg (by positivity) (add_nonneg (q _) (q _)))) (mul_nonneg (by positivity) (add_nonneg (len_nonneg _) (len_nonneg _)))
  have k a := (add_le_add (ker_mul (g := s.g) m deg τ j a).2 (ker_mul (g := s.g) m deg τ (j + 1) a).1).trans_eq (add_add_add_comm ..)
  simp only [← mul_add, ← eq m, eb, Nat.cast_mul] at k
  simp only [Set.indicator_of_mem h]
  grw [← k a, ← k (a + e), ← k (a - e), Factor.len_on _ m, ← length_homology_of_models m, ← length_homology_of_models m]
  replace main j := main (τ * y · ·) (m.rows j).1 n0 (by simpa) (by simpa) (fun _ _ => sub_add_cancel s.g g ▸ SetLike.mul_mem_graded narrow (deg ..))
    (fun j i => ⟨_, ⟨(y j i).2, deg ..⟩, rfl⟩) a
  have _i j := short (m.rows j).1
  have z : 0 ≤ (r + 1) * (cokerOf (K.homology j) s.g (τ * y · ·) (a + e) + kerOf (K.homology (j + 1)) s.g (τ * y · ·) (a - e)) :=
    mul_nonneg (by positivity) (add_nonneg (co_nonneg ..) (submoduleLength_nonneg ..))
  have co {α β : Type} [Fintype α] [Fintype β] (x : β → α → B) : cokerOf (K.homology j) s.g x a = kerOf (K.homology j) s.g x a + _ - _ := co_range ..
  simp only [co, ea, eb, Fintype.card_fin, Nat.cast_mul]
  linarith only [(main j).2, (main (j + 1)).1, z,
    mul_le_mul_of_nonneg_left (add_le_add (𝒮.ker_conj (a := a) (m.rows j).1 θ mem) (𝒮.ker_conj (a := a) (m.rows (j + 1)).1 θ mem)) n.cast_nonneg]

variable [Module ℝ G] (A : FormsAsCovers.Language.Rich 𝔸) (μ : 𝔸.Mod R → ℝ) (W : ℝ) (h : G)

structure Replaces (s : Step G) (f : Factor M) : Prop where
  nef : f.g ∈ A.nef
  le (X : 𝔸.Mod R) : μ (f.on X) ≤ W * μ X
  out {x : Arrow _} {n : ℕ} : 0 < n → HasCopies (line 𝒜 0) x.left (n * s.a) → HasCopies (line 𝒜 s.g) x.right (n * s.b) → ∀ X, μ (Ordinary.apply [x] X) ≤ n * (W * μ X) ∧
    ∀ J a u, Dom A h a → (∀ b, Dom A f.g b → side J (Ordinary.apply [x] X) (a + b) ≤ n * u) → side J (f.on X) a ≤ (2 * r + 3) * u + μ X

variable {A μ W h}

theorem iterate_factors_le_pow {F : List (Factor M)} (pos : 0 ≤ W) (le : ∀ f ∈ F, ∀ X, μ (f.on X) ≤ W * μ X) (X) : μ (ons F X) ≤ W ^ F.length * μ X := by
  induction F with
  | nil => simp [ons]
  | cons f F ih => rw [List.forall_mem_cons] at le; exact (le.1 (ons F X)).trans (by grw [ih le.2, List.length_cons, pow_succ', mul_assoc])

theorem generic_complex_bound_pow_length {I : Type} {l : List I} {s : I → Step G} {f : I → Factor M} (one : 1 ≤ W) (pos : ∀ X, 0 ≤ μ X) (rep : ∀ i ∈ l, Replaces A μ W h (s i) (f i)) {V N J x k}
    (term : IsTerm (l.map s) V N) (ne : N ≠ 0) (small : ∀ g, Dom A (k + (l.map (f · |>.g)).sum) g → Dom A h g ∧ side J (V.apply X) g ≤ N * x) (d : Dom A k a) :
    Dom A h a ∧ side J (ons (l.map f) X) a ≤ (2 * r + 3) ^ l.length * x + (2 * r + 4) ^ l.length * (W ^ l.length * μ X) := by
  induction l generalizing V N x k X a with
  | nil => cases term; exact (small a (by simpa)).imp_right fun h => le_add_of_le_of_nonneg h (by simpa using pos X)
  | cons i l ih =>
    obtain ⟨step, rest⟩ := List.forall_mem_cons.1 rep
    obtain _ | @⟨_, V, N, _, z, n, term, p, q⟩ := term
    obtain ⟨le, out⟩ := And.intro (step.out (n := n) (Nat.pos_of_ne_zero fun z => ne (by simp [z])) p q X).1 (step.out (Nat.pos_of_ne_zero fun z => ne (by simp [z])) p q (ons (l.map f) X)).2
    have key b (e : Dom A (f i).g b) := ih (X := Ordinary.apply [z] X) (x := n * x) rest term (left_ne_zero_of_mul ne)
      (fun g d => mul_assoc N n x ▸ small g (by rwa [add_assoc] at d)) (d.add e)
    have dom := add_zero a ▸ (key 0 (.zero step.nef)).1
    refine ⟨dom, (out J a ((2 * r + 3) ^ l.length * x + (2 * r + 4) ^ l.length * (W ^ (l.length + 1) * μ X)) dom fun b e => ?_).trans ?_⟩
    · refine le_of_eq_of_le (congrArg ENNReal.toReal (tsum_congr fun j => Large.cohomologyLength_congr₂ ((isFin _).ι.mapIso ((commutes_iterate_factors _).1 [z] X).some) _ j)) ((key b e).2.trans ?_)
      grw [le]; exact le_of_eq (by ring)
    have := pos X
    have last : μ (ons (l.map f) X) ≤ (2 * r + 4) ^ l.length * (W ^ (l.length + 1) * μ X) := by
      grw [iterate_factors_le_pow (W := W) (by positivity) (List.forall_mem_map.2 fun i m => (rest i m).le), List.length_map, ← one_le_pow₀ (a := (2 * r + 4 : ℝ)) (by linarith [r.cast_nonneg (α := ℝ)]), one_mul]
      gcongr <;> simp [one]
    grw [last, List.length_cons]; exact le_of_eq (by ring)

end FormsAsCovers.Summit.Robustness.Exact
