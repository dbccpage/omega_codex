import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.DeFinetti

noncomputable section

namespace SteinbergForms.Lifting.Field
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Equiv SteinbergRankThree.Bundles SteinbergRankThree.Bundles.DeFinettiTheory
open GaussianFoundations.Laurent (Op Products)
open scoped Classical

variable {k K N : Lin} [Tensor K] [Ranked N] {S T : Set Site} {π ρ : Perm Site}

variable (K N) in
structure Orders where
  κ : Op K →+* Op N
  test : Set Site → Set (Perm Site → Perm Site → N.Sub Unit)
  mono : Monotone test
  copy {S : Set Site} (h : Perm Site) : ∀ P ∈ test S, (fun g π => P (g * h) (π * h)) ∈ test (h '' S)
  fixed {S : Set Site} {g : Perm Site} : (∀ s ∈ S, g s = s) → ∀ P ∈ test S, P g = P 1
  finite {S : Set Site} {P} : P ∈ test S → ∃ A : Finset Site, ↑A ⊆ S ∧ ∀ g π ρ : Perm Site, (∀ s ∈ A, π s = ρ s) → P g π = P g ρ
  top (S : Set Site) : (fun _ _ => ⊤) ∈ test S
  stable {S : Set Site} {P} {a : Op K} : P ∈ test S → On Sᶜ a.graph → ∀ π, stable (κ a) (P 1 π)
  rk_eq {S : Set Site} {P} : P ∈ test S → ∀ π, rk (P 1 π) = rk (P 1 1)
  apart {S T : Set Site} : Disjoint S T → ∀ P ∈ test S, ∀ Q ∈ test T, P ⊓ Q ∈ test (S ∪ T) ∧ P ⊔ Q ∈ test (S ∪ T) ∧ rk (P 1 1 ⊓ Q 1 1) = rk (P 1 1) * rk (Q 1 1)
  inner (g : Perm Site) {R : Set Site} : R.Countable → (∀ s ∈ R, g s = s) → ∃ l : Filter (Op K), (∃ᶠ θ in l, IsUnit θ ∧ On Rᶜ θ.graph) ∧
    (∀ a, ∀ᶠ θ in l, θ * a = g • a * θ) ∧ ∀ S, ∀ P ∈ test S, ∀ᶠ θ in l, ∀ π, (toMap (κ θ)).image (P 1 π) = P g π

namespace Orders

def group (A : Finset Site) : Subgroup (Perm Site) := (Perm.ofSubtype (p := (· ∈ A))).range

instance (A) : Fintype (group A) := Set.fintypeRange _

theorem eventually_group (f : {s | π s ≠ s}.Finite) : ∀ᶠ A in Ultrafilter.of (atTop : Filter (Finset Site)), π ∈ group A := Ultrafilter.of_le _ <|
  (eventually_ge_atTop f.toFinset).mono fun A l => by
    have m s (n : π s ≠ s) : s ∈ A := l (by simpa)
    refine ⟨π.subtypePerm fun s => ?_, Perm.ofSubtype_subtypePerm _ m⟩
    by_cases e : π s = s; exacts [by rw [e], iff_of_true (m _ (by simpa)) (m s e)]

variable (N) in
abbrev lin : Lin := Ultraproduct (.of atTop) fun A => power N (group A)
variable (N) in
def Λ : Ultra (.of atTop) (fun A => power N (group A)) (lin N) := ultra ..

def op : (∀ A, Op (power N (group A))) →+* Op (lin N) := (exists_limOp (Λ N)).choose
theorem graph_op (r) : (op r).graph = (Λ N).lim fun i => (r i).graph := (exists_limOp (Λ N)).choose_spec r

def shift (π : Perm Site) (A) : Perm (group A) := if m : π ∈ group A then .mulRight ⟨π, m⟩ else 1

def τ (r : Op N) (π : Perm Site) : Op (lin N) := op fun A => Power.op r (shift π A)

def diag : Op N →+* Op (lin N) := op.comp (RingHom.pi fun _ => Power.hom _)

theorem diag_eq (r : Op N) : diag r = τ r 1 := congrArg op (funext fun A => Op.ext fun x => funext fun ρ => by simp [shift, Power.hom_apply, one_mem]; rfl)

theorem τ_mul (r s : Op N) (p : {s | π s ≠ s}.Finite) (q : {s | ρ s ≠ s}.Finite) : τ r π * τ s ρ = τ (r * s) (π * ρ) := by
  rw [τ, τ, ← map_mul, τ, ← Op.graph_inj, graph_op, graph_op]
  refine (Λ N).lim_congr (((eventually_group p).and (eventually_group q)).mono fun A ⟨a, b⟩ => congrArg _ (Op.ext fun x => funext fun _ => ?_))
  exact congrArg (fun t => r (s (x t))) (by simp [shift, a, b, mul_mem a b, mul_assoc])

def value (P : Perm Site → N.Sub Unit) : (lin N).Sub Unit := (Λ N).lim fun _ => Power.sum (P ·)

variable (P Q : Perm Site → N.Sub Unit)

theorem value_inf : value P ⊓ value Q = value fun π => P π ⊓ Q π := by simp [value, ← Power.sum_inf]
theorem value_sup : value P ⊔ value Q = value fun π => P π ⊔ Q π := by simp [value, ← Power.sum_sup]
theorem value_top : value (fun _ => (⊤ : N.Sub Unit)) = ⊤ := by rw [← (Λ N).lim_top, value]; congr 1; ext; simp

theorem rk_value {P : Perm Site → N.Sub Unit} {x} (h : ∀ π, rk (P π) = x) : rk (value P) = x :=
  tendsto_nhds_unique ((Λ N).tendsto_rk _) (by simp [Power.rk_sum, h])

theorem image_value (r : Op N) (f : {s | π s ≠ s}.Finite) : (toMap (τ r π)).image (value P) = value fun ρ => (toMap r).image (P (ρ * π)) := by
  refine .trans (b := (Λ N).lim fun A => (toMap (Power.op r (shift π A))).image (Power.sum (P ·))) ?_
    ((Λ N).lim_congr ((eventually_group f).mono fun A m => ?_))
  · simp only [τ, value, Lin.Map.image, graph_toMap, graph_op, Lin.Sub.relImage, (Λ N).lim_map _ trivial, (Λ N).lim_comap _ trivial, (Λ N).lim_inf trivial trivial]
  have e (ρ : group A) : ρ * π = shift π A ρ := by simp [shift, m]
  simp only [e]; generalize shift π A = σ
  ext x; simp only [Lin.Map.mem_image, Power.mem_sum]
  refine ⟨fun ⟨y, h, e⟩ ρ => ⟨_, h _, e ▸ rfl⟩, fun h => ?_⟩
  choose y h e using h
  exact ⟨fun _ ρ => y (σ.symm ρ) (), fun ρ => by simpa using h (σ.symm ρ), funext₂ fun _ ρ => (congrArg (fun t => r (y t ())) (σ.symm_apply_apply ρ)).trans (congrFun (e ρ) ())⟩

variable (Z : Orders K N)

def gen (S : Set Site) : Set (Perm Site → Op (lin N)) :=
  {r | ∃ (a : Op K) (π : Perm Site), On S a.graph ∧ {s | π s ≠ s}.Finite ∧ {s | π s ≠ s} ⊆ S ∧ r = fun g => τ (Z.κ (g • a)) (g * π * g⁻¹)}

def symmetric : Symmetric (lin N) where
  gen := Z.gen
  test S := {X | ∃ P ∈ Z.test S, X = fun g => value fun ρ => P g (ρ * g)}
  gen_mono _ _ l _ := fun ⟨a, π, o, f, s, e⟩ => ⟨a, π, On.mono o l, f, s.trans l, e⟩
  test_mono _ _ l _ := fun ⟨P, p, e⟩ => ⟨P, Z.mono l p, e⟩
  gen_copy h _ := fun ⟨a, π, o, f, s, e⟩ => ⟨h • a, h * π * h⁻¹, by simpa using On.image o h, moved_conj h π ▸ f.image h, moved_conj h π ▸ Set.image_mono s,
    by simp [e, mul_smul, mul_assoc]⟩
  test_copy h _ := fun ⟨P, p, e⟩ => ⟨_, Z.copy h P p, by simp [e, mul_assoc]⟩
  gen_fixed {_ g} f _ := fun ⟨a, π, o, _, s, e⟩ => by
    simp [e, show g • a = a from Op.graph_inj.1 (by simpa [-Op.graph_inj] using On.fixed o f), conj_eq (π := π) fun _ n => f _ (s n)]
  test_fixed f _ := fun ⟨P, p, e⟩ => by
    obtain ⟨A, l, h⟩ := Z.finite p
    simp only [e, Z.fixed f P p]; exact congrArg _ (funext fun ρ => h _ _ _ fun s m => by simp [f s (l m)])
  top S := ⟨_, Z.top S, by simp [value_top]⟩
  commute d := by
    rintro _ ⟨a, π, o, f, s, rfl⟩ _ ⟨b, ρ, o', f', s', rfl⟩
    simp [commute_iff_eq, τ_mul _ _ f f', τ_mul _ _ f' f, ((Absolute.commute_of_on o (On.compl o' d)).map Z.κ).eq,
      (Perm.Disjoint.commute fun x => or_iff_not_and_not.2 fun n => Set.disjoint_left.1 d (s n.1) (s' n.2)).eq]
  stable d := by
    rintro _ ⟨a, π, o, f, s, rfl⟩ _ ⟨P, p, rfl⟩
    obtain ⟨A, l, h⟩ := Z.finite p
    simp only [one_smul, one_mul, inv_one, mul_one, stable_iff, image_value _ _ f, ← inf_eq_left, value_inf]
    refine congrArg _ (funext fun ρ => inf_eq_left.2 ?_)
    rw [h 1 (ρ * π) ρ fun x m => congrArg ρ (by_contra fun n => Set.disjoint_left.1 d (s n) (l m))]
    exact stable_iff.1 (Z.stable p (On.compl o d.symm) ρ)
  apart d := by
    rintro _ ⟨P, p, rfl⟩ _ ⟨Q, q, rfl⟩
    obtain ⟨a, b, c⟩ := Z.apart d P p Q q
    refine ⟨⟨_, a, funext fun _ => value_inf ..⟩, ⟨_, b, funext fun _ => value_sup ..⟩, ?_⟩
    simp only [mul_one, value_inf, rk_value (Z.rk_eq p), rk_value (Z.rk_eq q), ← c]; exact rk_value (Z.rk_eq a)
  inner g R c fix := by
    obtain ⟨l, ne, x, y⟩ := Z.inner g c fix
    choose π fin sub eq using exists_finitary g
    refine ⟨(l ×ˢ atTop).map fun p h => τ (Z.κ (h • p.1)) (h * π p.2 * h⁻¹), frequently_map.2 ?_, fun S _ => ⟨?_, ?_⟩⟩
    · refine (frequently_prod_and.2 ⟨ne, frequently_true_iff_neBot _ |>.2 atTop_neBot⟩).mono fun ⟨θ, A⟩ ⟨⟨u, o⟩, _⟩ => ⟨?_, ?_⟩
      · have f : {s | (π A)⁻¹ s ≠ s}.Finite := (fin A).subset fun _ n e => n (Perm.inv_eq_iff_eq.2 e.symm)
        obtain ⟨v, a, b⟩ := isUnit_iff_exists.1 (u.map Z.κ)
        exact isUnit_iff_exists.2 ⟨τ v (π A)⁻¹, by simp [τ_mul _ _ (fin A) f, τ_mul _ _ f (fin A), a, b, ← diag_eq]⟩
      obtain ⟨S, s, c, o⟩ := On.exists_countable o
      exact ⟨_, Set.union_subset (t := {s | π A s ≠ s}) s fun s n m => n (sub A s (fix s m)), c.union (fin A).countable, θ, π A, On.inl o, fin A, le_sup_right, rfl⟩
    · rintro _ ⟨a, ρ, -, f, -, rfl⟩
      refine eventually_map.2 (((x a).prod_mk (eventually_ge_atTop f.toFinset)).mono fun ⟨θ, A⟩ ⟨e, l⟩ => ?_)
      have := conj_eq (π := ρ) (g := g⁻¹ * π A) fun s n => by simp [eq A s (l (by simpa))]
      simp only [one_smul, one_mul, inv_one, mul_one]
      rw [τ_mul _ _ (fin A) f, τ_mul _ _ (moved_conj g ρ ▸ f.image g) (fin A), ← map_mul, ← map_mul, e]
      nth_rw 2 [← this]; congr 1; group
    rintro _ ⟨P, p, rfl⟩
    obtain ⟨B, -, h⟩ := Z.finite p
    refine eventually_map.2 (((y S P p).prod_mk (eventually_ge_atTop B)).mono fun ⟨θ, A⟩ ⟨e, l⟩ => ?_)
    simp only [one_smul, one_mul, inv_one, mul_one, turn_eq_image, image_value _ _ (fin A)]
    exact congrArg _ (funext fun ρ => (e _).trans (h _ _ _ fun s m => congrArg ρ (eq A s (l m))))

variable [Tensor k] [Complete k] [IsRich k] [Complete K] [IsRich K] [Products K]

theorem exists_field (q : ℚ →+* Op k) (j : SitedFieldEmbedding k K) (hosts : SolvesCountableSystems (fun b r => r = Z.κ (b.map j.toHom)) fun T r =>
      (∀ a, On Tᶜ a.graph → Commute r (Z.κ a)) ∧ ∀ P ∈ Z.test Tᶜ, ∀ π, DeFinettiTheory.stable r (P 1 π)) :
    ∃ (F : Lin) (_ : Tensor F) (_ : Complete F) (_ : IsRich F) (e : SitedFieldEmbedding K F) (Φ : (Perm Site → N.Sub Unit) → F.Sub Unit), Absolute (e.comp j) ∧
      ∀ S, S.Countable → ∀ P ∈ Z.test S, rk (Φ (P 1)) = rk (P 1 1) ∧ (∀ g, Φ (fun π => P g (π * g)) = perm g (Φ (P 1))) ∧
        (∀ a, a * a = a → (∀ π, P 1 π = (toMap (Z.κ a)).image ⊤) → Φ (P 1) = e a.range) ∧
        ∀ Q ∈ Z.test S, P ⊓ Q ∈ Z.test S → P ⊔ Q ∈ Z.test S → Φ (P 1 ⊓ Q 1) = Φ (P 1) ⊓ Φ (Q 1) ∧ Φ (P 1 ⊔ Q 1) = Φ (P 1) ⊔ Φ (Q 1) := by
  have one : {s | (1 : Perm Site) s ≠ s}.Finite := by simp
  obtain ⟨F, _, _, _, e, Φ, good, abs, a, b⟩ := Field.exists_field q Z.symmetric j (diag.comp Z.κ)
    (fun a => (exists_on a.graph).imp fun _ o => ⟨o.1, a, 1, o.2, one, by simp, by simp [diag_eq]⟩)
    (hosts.map diag (fun _ _ => congrArg _) fun T r _ ⟨c, s⟩ S d => ⟨fun _ ⟨a, π, o, f, _, e⟩ => by
      simp [e, diag_eq, commute_iff_eq, τ_mul _ _ one f, τ_mul _ _ f one, (c a (On.compl o d)).eq], fun _ ⟨P, p, e⟩ => by
      simp only [e, diag_eq, mul_one, stable_iff, image_value _ _ one, ← inf_eq_left, value_inf]
      exact congrArg _ (funext fun ρ => inf_eq_left.2 (stable_iff.1 (s P (Z.mono d.subset_compl_left p) ρ)))⟩)
  refine ⟨F, ‹_›, ‹_›, ‹_›, e, fun P => Φ (value P), abs, fun S c P p => ?_⟩
  replace a {P} (p : P ∈ Z.test S) := a S c _ ⟨P, p, rfl⟩
  simp only [mul_one] at a
  obtain ⟨x, y, z⟩ := b _ (a p).1
  refine ⟨x.trans (rk_value (Z.rk_eq p)), (a p).2, fun u i h => y u i ?_, fun Q q i s => ?_⟩
  · rw [funext h, ← image_value (fun _ => ⊤) _ one, value_top, ← diag_eq]
    ext; simp [Laurent.unit_fun_eq, Laurent.exists_unit_fun]
  specialize z _ (a q).1
  rw [value_inf, value_sup] at z
  exact z (a i).1 (a s).1

end Orders
end SteinbergForms.Lifting.Field
