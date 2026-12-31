import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.ChineseRemainder

noncomputable section

namespace SteinbergForms.Round
open CategoryTheory Cx Filter Set Matrix

variable {σ : Type} {𝔅 : Bundles σ} {F G A B : Cx 𝔅} {K : Theory 𝔅} {Γ Γ' : Set (Theory 𝔅)} {ε : ℝ}

structure Part (F : Cx 𝔅) where
  {X : Cx 𝔅}
  b : X ⟶ F

namespace Part

instance : Preorder (Part F) where
  le p q := ∃ f, f ≫ q.b = p.b
  le_refl _ := ⟨𝟙 _, by simp⟩
  le_trans _ _ _ := fun ⟨f, h⟩ ⟨g, k⟩ => ⟨f ≫ g, by simp [h, k]⟩

abbrev zero : Part F := ⟨(0 : free (𝔅.O 0) Empty 0 ⟶ F)⟩
abbrev join (p q : Part F) : Part F := ⟨desc p.b q.b⟩
abbrev map (g : F ⟶ G) (p : Part F) : Part G := ⟨p.b ≫ g⟩

theorem le_join (p q : Part F) : p ≤ p.join q ∧ q ≤ p.join q := ⟨⟨lift (𝟙 _) 0, by simp⟩, lift 0 (𝟙 _), by simp⟩

theorem ρ_le {p q : Part F} (l : p ≤ q) (K : Theory 𝔅) : K.ρ p.b ≤ K.ρ q.b := have ⟨_, e⟩ := l; e ▸ K.le_right ..
theorem rank_le {p q : Part F} (l : p ≤ q) (K : Theory 𝔅) {w N} (s : Sec 𝔅 w N) : K.rank p.b s ≤ K.rank q.b s := have ⟨_, e⟩ := l; e ▸ K.rank_le_right ..

theorem ρ_join (p q : Part F) (K : Theory 𝔅) : K.ρ (p.join q).b = K.ρ p.b + K.ρ (q.b ≫ toMappingCone p.b) := by
  rw [← K.cokernel (f := lift (𝟙 _) 0) (c := toMappingCone p.b) (by simpa using exact_cokernel₂ p.b)]
  refine congrArg₂ _ (by simp) (le_antisymm ?_ (K.le_of_comp (lift 0 (𝟙 _)) (𝟙 _) (by simp [desc_comp])))
  grw [desc_comp, K.desc_le, K.of_null (exact_cokernel₂ _).null, zero_add]

end Part

variable {S T : Set (Part F)} {p : Part F}

structure Closed (S : Set (Part F)) : Prop where
  zero : .zero ∈ S
  join {p q : Part F} : p ∈ S → q ∈ S → p.join q ∈ S

def along (S : Set (Part F)) : Filter (Part F) := ⨅ p ∈ S, 𝓟 {q | q ∈ S ∧ p ≤ q}

theorem along_ge (m : p ∈ S) : ∀ᶠ q in along S, q ∈ S ∧ p ≤ q := mem_iInf_of_mem p (mem_iInf_of_mem m fun _ => id)

theorem Closed.neBot (h : Closed S) : (along S).NeBot :=
  (hasBasis_biInf_principal (s := fun p => {q | q ∈ S ∧ p ≤ q}) (fun p a q b => ⟨_, h.join a b, fun _ k => k.imp_right (p.le_join q).1.trans,
    fun _ k => k.imp_right (p.le_join q).2.trans⟩) ⟨_, h.zero⟩).neBot_iff.2 fun m => ⟨_, m, le_rfl⟩

theorem Closed.largest (h : Closed S) (K : Theory 𝔅) (e : 0 < ε) : ∀ᶠ p in along S, p ∈ S ∧ ∀ q ∈ S, K.ρ q.b ≤ K.ρ p.b + ε := by
  have l := isLUB_csSup (s := (K.ρ ·.b) '' S) ⟨_, _, h.zero, rfl⟩ ⟨_, forall_mem_image.2 fun _ _ => K.le_target _⟩
  obtain ⟨_, ⟨p, m, rfl⟩, u, -⟩ := l.exists_between_sub_self e
  exact (along_ge m).mono fun r k => ⟨k.1, fun q n => by linarith [l.1 ⟨q, n, rfl⟩, Part.ρ_le k.2 K]⟩

def VanishesInParts (p : Part F) (S : Set (Part F)) (K : Theory 𝔅) : Prop := ∀ ε > 0, ∃ q ∈ S, ∃ f, f ≫ q.b = p.b ∧ K.ρ f ≤ ε
def Kills (S : Set (Part F)) (K : Theory 𝔅) : Prop := ∀ p ∈ S, VanishesInParts p S K

theorem VanishesInParts.mono (h : VanishesInParts p S K) (l : S ⊆ T) : VanishesInParts p T K := fun ε e => (h ε e).imp fun _ k => k.imp_left (l ·)

theorem Theory.Mid.vanishesInParts_of_mid {K₁ K₂ K₃ : Theory 𝔅} (h : Mid K₁ K₂ K₃) (a : Kills S K₁) (b : VanishesInParts p S K₃) : VanishesInParts p S K₂ := fun _ e =>
  have ⟨q, m, f, s, l⟩ := b _ (half_pos e)
  have ⟨r, n, g, t, u⟩ := a q m _ (half_pos e)
  ⟨r, n, f ≫ g, by simp [s, t], by linarith [h f g]⟩

theorem Kills.smul (h : Kills S K) (c : NNReal) : Kills S (c • K) := fun p m _ e =>
  have ⟨θ, z, l⟩ := exists_pos_mul_lt e (c : ℝ)
  have ⟨q, n, f, s, u⟩ := h p m θ z
  ⟨q, n, f, s, by grw [Theory.smul_ρ, u, l]⟩

abbrev system (S : Set (Part F)) : System 𝔅 := ⟨S, (·.1.X), fun p q f => f ≫ q.1.b = p.1.b, by simp, fun h k => by simp [h, k]⟩

theorem Kills.bound (h : Kills S K) : (system S).Bound K 0 := fun p ε e => have ⟨q, m, f, k⟩ := h p p.2 ε e; ⟨⟨q, m⟩, f, by simpa⟩

def core (Γ : Set (Theory 𝔅)) (T : Set (Part F)) : Set (Part F) := ⋃₀ {S | S ⊆ T ∧ ∀ K ∈ Γ, Kills S K}

theorem core_subset : core Γ T ⊆ T := sUnion_subset fun _ h => h.1
theorem subset_core (l : S ⊆ T) (h : ∀ K ∈ Γ, Kills S K) : S ⊆ core Γ T := subset_sUnion_of_mem ⟨l, h⟩
theorem kills_core (m : K ∈ Γ) : Kills (core Γ T) K := fun p ⟨_, h, n⟩ => (h.2 K m p n).mono (subset_core h.1 h.2)
theorem core_mono (h : Γ' ⊆ Γ) (l : S ⊆ T) : core Γ S ⊆ core Γ' T := subset_core (core_subset.trans l) fun _ m => kills_core (h m)

theorem map_core {V} (g : F ⟶ G) (m : p ∈ core Γ univ) (l : ∀ q : Part F, q.map g ∈ V) : p.map g ∈ core Γ V :=
  subset_core (S := .map g '' core Γ univ) (image_subset_iff.2 fun q _ => l q) (fun _ k => forall_mem_image.2 fun q n ε e =>
    have ⟨r, a, f, b, c⟩ := kills_core k q n ε e; ⟨_, ⟨r, a, rfl⟩, f, by simp [← b], c⟩) ⟨p, m, rfl⟩

theorem Closed.core (h : Closed T) : Closed (core Γ T) where
  zero := subset_core (S := {.zero}) (by simp [h.zero]) (by rintro K - _ rfl ε e; exact ⟨_, rfl, 0, by simp [e.le]⟩) rfl
  join a b := by
    refine subset_core (S := image2 Part.join (Round.core Γ T) (Round.core Γ T)) (image2_subset_iff.2 fun _ a _ b => h.join (core_subset a) (core_subset b))
      (fun K k => forall_mem_image2.2 fun p a q b ε e => ?_) (mem_image2_of_mem a b)
    obtain ⟨p', m, f, s, l⟩ := kills_core k p a _ (half_pos e)
    obtain ⟨q', n, g, t, u⟩ := kills_core k q b _ (half_pos e)
    exact ⟨_, mem_image2_of_mem m n, desc (f ≫ lift (𝟙 _) 0) (g ≫ lift 0 (𝟙 _)), by simp [desc_comp, s, t], by grw [K.desc_le, K.le_left, K.le_left]; linarith⟩

namespace Part
variable (p : Part F) (e : Part (cone p.b))

theorem rows : F.d * (mat e.b).toRows₁ + mat p.b * (mat e.b).toRows₂ = (mat e.b).toRows₁ * e.X.d ∧
    -(p.X.d * (mat e.b).toRows₂) = (mat e.b).toRows₂ * e.X.d := by
  have := d_mat e.b
  rw [← fromRows_toRows (mat e.b), fromBlocks_mul_fromRows, fromRows_mul, fromRows_ext_iff] at this; simpa

@[simps] abbrev cocycle : Cocycle e.X p.X :=
  ⟨-(mat e.b).toRows₂, neg_mem fun i j => Bundles.When.mono (mat_maps e.b (.inr i) j) (by dsimp; omega), by simp [← (p.rows e).2]⟩

abbrev attach : Part F := ⟨hom (F := glue (p.cocycle e)) (fromCols (mat p.b) (mat e.b).toRows₁) (cols_maps (mat_maps _) fun i => mat_maps e.b (.inl i))
  (by blocks [d_mat, ← (p.rows e).1])⟩

theorem inl_attach : inl _ ≫ (p.attach e).b = p.b := by ext1; simp

theorem cone_attach : ∃ i : cone (p.attach e).b ≅ cone e.b, coneMap (inl _) (𝟙 F) ((p.inl_attach e).trans (by simp)) = toMappingCone e.b ≫ i.inv := by
  let l : Like (cone e.b) (cone (p.attach e).b) :=
    { e := Equiv.sumAssoc .., line := by simp, deg := by simp, d := by rintro ((i | i) | i) ((j | j) | j) <;> simp }
  refine ⟨(asIso l.map).symm, ?_⟩
  ext i j; obtain ⟨i, rfl⟩ := l.e.surjective i
  refine Eq.trans ?_ (l.matrix_mul (mat (toMappingCone e.b)) i j).symm
  rcases i with (i | i) | i <;> rcases j with j | j <;> simp [l, one_apply]

end Part

inductive Hull (Γ : Set (Theory 𝔅)) (S : Set (Part F)) : Part F → Prop
  | of {p : Part F} : p ∈ S → Hull Γ S p
  | attach {p : Part F} {e} : Hull Γ S p → e ∈ core Γ univ → Hull Γ S (p.attach e)

theorem kills_hull (h : ∀ Q, Kills (core Γ (univ : Set (Part Q))) K) (k : ∀ p ∈ S, VanishesInParts p {q | Hull Γ S q} K) : Kills {q | Hull Γ S q} K := fun p m => by
  induction m with
  | of m => exact k _ m
  | @attach p e _ m i =>
    intro ε z
    obtain ⟨e', n, g, t, u⟩ := h _ e m _ (half_pos z)
    obtain ⟨q, a, f, s, l⟩ := i _ (half_pos z)
    let c : cone p.b ⟶ cone q.b := coneMap f (𝟙 F) (by simp [s])
    obtain ⟨x, -, y, -, r⟩ := exists_rows (mat_maps e'.b)
    have o : mat e.b = fromRows (x * mat g) (y * mat g) := by simp [← t, r]
    have v : mat (e'.b ≫ c) = fromRows x (mat f * y) := by blocks [c, r]
    let g' : (p.attach e).X ⟶ (p.attach e').X := glueMap (𝟙 _) g (by simp [o, r])
    let f' : (p.attach e').X ⟶ (q.attach (e'.map c)).X := glueMap f (𝟙 _) (by simp [-mat_comp, v, r])
    refine ⟨_, Hull.attach a (map_core c n fun _ => trivial), g' ≫ f', by ext1; blocks [f', g', ↓v, o, ← congrArg mat s], ?_⟩
    grw [K.ghost (exact_glue _), show g' ≫ snd _ = snd _ ≫ g by ext1; blocks [g'], show inl _ ≫ f' = f ≫ inl _ by ext1; blocks [f'], K.le_right, K.le_left]
    linarith

theorem attach_core {e} (m : p ∈ core Γ univ) (n : e ∈ core Γ univ) : p.attach e ∈ core Γ univ :=
  subset_core (subset_univ _) (fun _ k => kills_hull (fun _ => kills_core k) fun q a => (kills_core k q a).mono fun _ => Hull.of) ((Hull.of m).attach n)

def strict (Γ : NNReal → Set (Theory 𝔅)) (T : NNReal → Set (Part F)) : Set (Part F) := {p | ∃ β > 0, p ∈ core (Γ β) (T β)}

theorem closed_strict {Γ : NNReal → Set (Theory 𝔅)} {T : NNReal → Set (Part F)} (m : Monotone Γ) (a : Antitone T) (h : ∀ β, Closed (T β)) :
    Closed (strict Γ T) where
  zero := ⟨1, one_pos, (h _).core.zero⟩
  join := fun ⟨_, p, x⟩ ⟨_, q, y⟩ => ⟨_, lt_min p q, (h _).core.join (core_mono (m inf_le_left) (a inf_le_left) x) (core_mono (m inf_le_right) (a inf_le_right) y)⟩

end SteinbergForms.Round
