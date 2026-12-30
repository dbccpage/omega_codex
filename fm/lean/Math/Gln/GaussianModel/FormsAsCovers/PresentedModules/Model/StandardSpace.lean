import Gln.GaussianModel.Ramanujan.Field.Spaces.Functor
import Gln.GaussianModel.QuaternionForms.Rings.TensorPowers
import Gln.GaussianModel.Foundations.Nullstellensatz.CocycleCorrection.ImitationSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Language.Model
open CategoryTheory Limits RamanujanBound GaussianFoundations GaussianFoundations.Laurent Filter Finset
attribute [local instance] Abelian.hasFiniteBiproducts

variable (R : Type) [OpField R] (A : Type*) [Category A] [Abelian A]

def remote : Filter R where
  sets := {s | ∃ T : Set Site, T.Countable ∧ ∀ c, Lies Tᶜ c → c ∈ s}
  univ_sets := ⟨∅, by simp⟩
  sets_of_superset := fun ⟨T, c, h⟩ l => ⟨T, c, fun x m => l (h x m)⟩
  inter_sets := fun ⟨_, c, h⟩ ⟨_, d, k⟩ => ⟨_, c.union d, fun x l => ⟨h x (l.mono (by simp)), k x (l.mono (by simp))⟩⟩

structure Whole [Length A] where
  W : A
  op : R →+* End W
  onto : Function.Surjective op
  one : len W = 1
  retract {X Y : A} : len X ≤ len Y → ∃ (i : X ⟶ Y) (p : Y ⟶ X), i ≫ p = 𝟙 X

variable {R A} {W X Y Z : A} {𝔅 : Type}

def CommutesWithRemote (σ : R → (X ⟶ X)) (τ : R → (Y ⟶ Y)) (f : X ⟶ Y) : Prop := ∀ᶠ c in remote R, σ c ≫ f = f ≫ τ c

omit [Abelian A] in
theorem CommutesWithRemote.comp {σ τ} {ρ : R → (Z ⟶ Z)} {f : X ⟶ Y} {g} (a : CommutesWithRemote σ τ f) (b : CommutesWithRemote τ ρ g) : CommutesWithRemote σ ρ (f ≫ g) :=
  (a.and b).mono fun _ h => by rw [reassoc_of% h.1, h.2, Category.assoc]

structure Product (op : R → (W ⟶ W)) (σ : R → (X ⟶ X)) (x : 𝔅 → (X ⟶ X)) where
  n : ℕ
  u : Fin n → (X ⟶ W)
  v : Fin n → (W ⟶ X)
  (S T : Set Site)
  countable : (S ∪ T).Countable
  disjoint : Disjoint S T
  total : ∑ j, u j ≫ v j = 𝟙 X
  corner (i j) : ∃ e, Lies T e ∧ v i ≫ u j = op e
  y : 𝔅 → R
  lies (b) : Lies S (y b)
  acts (b j) : x b ≫ u j = u j ≫ op (y b)
  spectator {c} : Lies (S ∪ T)ᶜ c → ∀ j, σ c ≫ u j = u j ≫ op c

theorem lies_of_commute {T : Set Site} (c : T.Countable) {y : R} (h : ∀ a, Lies Tᶜ a → a * y = y * a) : Lies T y := (lies_iff c).2 fun g f =>
  have ⟨θ, u, l, e⟩ := OpField.swaps g T (fun _ => y) c f
  u.mul_right_cancel ((e 0).symm.trans (h θ l))

variable (R) in
theorem exists_remote {T : Set Site} (c : T.Countable) : ∃ μ : R →+* R, ∀ a, Lies Tᶜ (μ a) :=
  have ⟨f, e, _⟩ := Nullstellensatz.Correction.exists_embedding Set.countable_empty c (by simp)
  ⟨QuaternionForms.moveHom f, fun a => (QuaternionForms.lies_move f (Nominal.lies a)).mono (by simp [e])⟩

namespace Whole
variable [Length A] (F : Whole R A)

theorem injective : Function.Injective F.op := (injective_iff_map_eq_zero _).2 fun a z => by
  have := rank_action F.op a
  rw [z] at this
  simpa [F.one] using (rank_zero.symm.trans this).symm

theorem commutesWithRemote_op (f : F.W ⟶ F.W) : CommutesWithRemote (F.op ·) (F.op ·) f := by
  obtain ⟨y, rfl⟩ := F.onto f
  obtain ⟨T, c, l⟩ := exists_lies y
  exact ⟨T, c, fun a k => (Apart.commute ⟨T, l, k⟩).map F.op⟩

theorem exists_frame (F : Whole R A) (κ : Type) [Fintype κ] [DecidableEq κ] {e : X ⟶ X} (idem : e ≫ e = e) (l : len Y = Fintype.card κ * rank e) :
    ∃ (a : κ → (X ⟶ Y)) (b : κ → (Y ⟶ X)), (∀ i j, a i ≫ b j = if i = j then e else 0) ∧ ∑ i, b i ≫ a i = 𝟙 Y := by
  obtain ⟨I, i, p, s, rfl⟩ := IsIdempotentComplete.idempotents_split X e idem
  have := mono_of_mono_fac s; have := epi_of_epi_fac s
  have k : len (⨁ fun _ : κ => I) = len Y := by simp [l, len_biproduct, rank_epi_comp, rank_of_mono]
  obtain ⟨f, _, t⟩ := F.retract k.le
  have := mono_of_mono_fac t; have := isIso_of_mono_of_len_le f k.ge
  refine ⟨fun j => p ≫ biproduct.ι (fun _ => I) j ≫ f, fun j => inv f ≫ biproduct.π _ j ≫ i, fun j l => by by_cases h : j = l <;> simp [h], ?_⟩
  simpa [reassoc_of% s, Preadditive.comp_sum, Preadditive.sum_comp, -biproduct.total] using inv f ≫= (biproduct.total (f := fun _ : κ => I) =≫ f)

theorem exists_units (F : Whole R A) (κ : Type) [Fintype κ] [DecidableEq κ] {T : Set Site} (c : T.Countable) {e : lying R Tᶜ} (idem : e.1 * e = e)
    (l : 1 = Fintype.card κ * ‖e.1‖) : ∃ α β : κ → lying R Tᶜ, (∀ i j, β j * α i = if i = j then e else 0) ∧ ∑ i, α i * β i = 1 := by
  obtain ⟨a, b, p, q⟩ := F.exists_frame κ (e := F.op e) (Y := F.W) ((F.op.map_mul ..).symm.trans (congrArg _ idem)) (by rwa [rank_action, F.one, one_mul])
  obtain ⟨α, rfl⟩ := F.onto.comp_left a
  obtain ⟨β, rfl⟩ := F.onto.comp_left b
  obtain ⟨_, -, k⟩ := exists_lies (α, β)
  obtain ⟨g, fix, k⟩ := Lies.exists_copy e.2 c k
  refine ⟨fun i => ⟨g • α i, (lies_prod.1 k).1.apply i⟩, fun i => ⟨g • β i, (lies_prod.1 k).2.apply i⟩, fun i j => Subtype.ext ?_, Subtype.ext ?_⟩
  · have : β j * α i = if i = j then e.1 else 0 := F.injective (by rw [map_mul, apply_ite F.op, map_zero]; exact p i j)
    change g • _ * g • _ = _
    rw [← smul_mul', this]; split_ifs <;> simp [fix]
  · have : ∑ i, α i * β i = 1 := F.injective (by simp only [map_sum, map_mul, map_one]; exact q)
    simpa [smul_sum] using congrArg (g • ·) this

theorem nonempty_product {σ : R → (X ⟶ X)} {x : 𝔅 → (X ⟶ X)} (pos : 0 < len X) (std : ∀ f : X ⟶ F.W, CommutesWithRemote σ (F.op ·) f)
    (comm : ∀ c b, σ c ≫ x b = x b ≫ σ c) : Nonempty (Product (W := F.W) (F.op ·) σ x) := by
  obtain ⟨n, big⟩ := exists_nat_ge (len X ⊔ (len X)⁻¹)
  rw [sup_le_iff] at big
  have np := pos.trans_le big.1
  obtain ⟨w, ext⟩ : ∃ w : Fin n → (X ⟶ F.W), ∀ {Z} {f g : Z ⟶ X}, (∀ j, f ≫ w j = g ≫ w j) → f = g := by
    obtain ⟨i, _, s⟩ := F.retract (X := X) (Y := ⨁ fun _ : Fin n => F.W) (by simpa [len_biproduct, F.one] using big.1)
    have := mono_of_mono_fac s
    exact ⟨(i ≫ biproduct.π _ ·), fun h => (cancel_mono i).1 (biproduct.hom_ext _ _ (by simpa))⟩
  have back (f : F.W ⟶ X) : CommutesWithRemote (F.op ·) σ f := (eventually_all.2 fun j => (std (w j)).and (F.commutesWithRemote_op (f ≫ w j))).mono fun c h => ext fun j => by
    rw [Category.assoc, (h j).2, Category.assoc, Category.assoc, (h j).1]
  obtain ⟨T₀, c₀, h⟩ := eventually_all.2 (std <| w ·)
  replace h (a : lying R T₀ᶜ) (j) : σ a ≫ w j = w j ≫ (F.op a).asHom := h a a.2 j
  obtain ⟨φ, hφ⟩ : ∃ φ : lying R T₀ᶜ →+* End X, ∀ a, (φ a).asHom = σ a := ⟨.mk' ⟨⟨(σ ·), ext fun j => (h 1 j).trans (by simp)⟩,
    fun a b => ext fun j => (h _ j).trans (by simp [h, reassoc_of% h])⟩ fun a b => ext fun j => (h _ j).trans <| .trans (by
      rw [h, h, ← Preadditive.comp_add]; exact _ ≫= F.op.map_add ..) (Preadditive.add_comp _ _ _ (σ a) (σ b) _).symm, fun _ => rfl⟩
  have mul (a b : lying R T₀ᶜ) : σ a ≫ σ b = σ ↑(b * a) := by simp only [← hφ]; exact (φ.map_mul b a).symm
  obtain ⟨q, idem, norm, rk⟩ : ∃ q : lying R T₀ᶜ, q * q = q ∧ ‖q.1‖ = (len X)⁻¹ / n ∧ rank (σ q) = len X * ((len X)⁻¹ / n) := by
    obtain ⟨q, i, e⟩ := exists_idempotent (R := R) (by positivity) ((div_le_one np).2 big.2)
    obtain ⟨μ, l⟩ := exists_remote R c₀
    exact ⟨μ.codRestrict (lying R _) l q, by rw [← map_mul, i], (norm_ringHom μ q).trans e, by rw [← hφ, ← e]; exact rank_action (φ.comp (μ.codRestrict _ l)) q⟩
  obtain ⟨a, b, ab, ba⟩ := F.exists_frame (Fin n) (e := σ q) (Y := F.W) (by rw [mul, idem]) (by rw [rk, F.one, Fintype.card_fin]; field_simp)
  obtain ⟨T₁, c₁, far⟩ : ∀ᶠ c in remote R, Lies T₀ᶜ c ∧ q.1 ⫫ c ∧ ∀ i, _ := Eventually.and ⟨T₀, c₀, fun _ => id⟩ <|
    .and ((exists_lies q.1).imp fun T h => ⟨h.1, fun _ l => ⟨T, h.2, l⟩⟩) (eventually_all.2 fun i => (std (a i)).and (back (b i)))
  obtain ⟨p, lp, idem', norm'⟩ : ∃ p : lying R T₀ᶜ, Lies T₁ᶜ p.1 ∧ p.1 * p = p ∧ ‖p.1‖ = len X / n := by
    obtain ⟨p, i, e⟩ := exists_idempotent (R := R) (by positivity) ((div_le_one np).2 big.1)
    obtain ⟨μ, l⟩ := exists_remote R c₁
    exact ⟨⟨μ p, (far _ (l p)).1⟩, l p, by rw [← map_mul, i], (norm_ringHom μ p).trans e⟩
  obtain ⟨cm, prod⟩ := OpField.tensor (far _ lp).2.1
  obtain ⟨α, β, αβ, βα⟩ := F.exists_units (Fin n × Fin n) c₀ (e := q * p) (IsIdempotentElem.mul_of_commute cm (congrArg Subtype.val idem) idem')
    (by rw [Subring.coe_mul, prod, norm, norm', Fintype.card_prod, Fintype.card_fin]; push_cast; field_simp)
  replace αβ (i j) : σ (α i) ≫ σ (β j) = if i = j then σ p ≫ σ q else 0 := by
    rw [mul, mul, αβ]; split_ifs; exacts [rfl, (hφ _).symm.trans φ.map_zero]
  replace βα : ∑ i, σ (β i) ≫ σ (α i) = 𝟙 X := by simp only [mul]; simp only [← hφ]; exact (map_sum φ ..).symm.trans ((congrArg φ βα).trans φ.map_one)
  have qa (i) : σ q ≫ a i = a i := by simpa [Preadditive.comp_sum, reassoc_of% ab, ite_comp] using a i ≫= ba
  have qα (i) : σ q ≫ σ (α i) = σ (α i) := by
    have : σ p ≫ σ q ≫ σ (α i) = σ (α i) := by simpa [Preadditive.comp_sum, reassoc_of% αβ, ite_comp] using σ (α i) ≫= βα
    rw [← this, ← Category.assoc, mul q p, show p * q = q * p from Subtype.ext cm.symm, ← mul, Category.assoc, ← Category.assoc (σ q), mul q q, idem]
  choose y hy using fun s => F.onto (∑ i, b i ≫ x s ≫ a i)
  obtain ⟨T, sub, cT, on⟩ := lp.exists_countable
  let u (j) := ∑ i, σ (β (i, j)) ≫ a i
  obtain ⟨T₂, c₂, spec⟩ := eventually_all.2 (std <| u ·)
  refine ⟨n, u, fun j => ∑ i, b i ≫ σ (α (i, j)), (T₁ ∪ T₂) \ T, T, by simp [c₁, c₂, cT], Set.disjoint_sdiff_left, ?_, fun j l => ⟨if j = l then p else 0, ?_, ?_⟩, y,
    fun s => (lies_of_commute c₁ fun c l => F.injective ?_).mono fun _ m => ⟨.inl m, (sub · m)⟩, fun s j => ?_, fun l => spec _ (l.mono fun _ => by simp +contextual)⟩
  · rw [← βα, Fintype.sum_prod_type_right]
    simp [u, Preadditive.sum_comp, Preadditive.comp_sum, reassoc_of% ab, ite_comp, comp_ite, qα]
  · split_ifs; exacts [on, .of_fixed smul_zero]
  · obtain rfl | e := eq_or_ne j l
    · refine .trans ?_ ((ba =≫ _).trans (Category.id_comp _))
      simp [u, Preadditive.sum_comp, Preadditive.comp_sum, reassoc_of% αβ, ite_comp, comp_ite, qa, ((far _ lp).2.2 _).1]
    · rw [ite_eq_right e, map_zero]
      change _ = (0 : F.W ⟶ F.W)
      simp [u, Preadditive.sum_comp, Preadditive.comp_sum, reassoc_of% αβ, e]
  · rw [map_mul, map_mul, hy]
    change (∑ i, b i ≫ x s ≫ a i) ≫ F.op c = F.op c ≫ ∑ i, b i ≫ x s ≫ a i
    rw [Preadditive.sum_comp, Preadditive.comp_sum]
    exact sum_congr rfl fun i _ => by rw [reassoc_of% ((far c l).2.2 i).2, reassoc_of% comm, ((far c l).2.2 i).1]; simp
  · rw [hy]
    change _ = u j ≫ ∑ i, b i ≫ x s ≫ a i
    simp [u, Preadditive.sum_comp, Preadditive.comp_sum, reassoc_of% ab, ite_comp, comp_ite, reassoc_of% comm, qa]

end Whole
end FormsAsCovers.Language.Model
