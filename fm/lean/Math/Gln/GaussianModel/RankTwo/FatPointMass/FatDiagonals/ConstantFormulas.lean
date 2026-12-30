import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.GenericQuotient
import Gln.GaussianModel.RankTwo.GenericSurface.Basic

noncomputable section
namespace RankTwoForms.Diagonals
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Tails

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {B B' : Ω.Sub Unit} {ε δ δ' : ℝ}

theorem formula_induction (S : Members Ω) {P : Ω.Sub Unit → Prop} (const : ∀ C, S.const C → P C) (member : ∀ g m, P (perm g (S.member m)))
    (inf : ∀ X Y, P X → P Y → P (X ⊓ Y)) (sup : ∀ X Y, P X → P Y → P (X ⊔ Y)) (b : S.Formula B) : P B := by
  let Q {ι : Type} [Finite ι] (X : Ω.Sub ι) := ∃ (T : Set Site) (n : ℕ), T.Countable ∧ On T X ∧ ∀ (ρ : Type) [Finite ρ] (e : ι ↪ ρ) (Φ : Ω.Sub (ρ ⊕ Unit)),
    n ≤ Nat.card ρ → IsPacking Φ → S.const Φ → On Tᶜ Φ → P (pack Φ (X.comap (.pull e)))
  have image {ι κ : Type} [Finite ι] [Finite κ] {X : Ω.Sub ι} {Y : Ω.Sub κ} (R : Ω.Sub (ι ⊕ κ)) (r : ∀ P : Class Ω, P R)
      (eq : ∀ y, y ∈ Y ↔ ∃ x ∈ X, Sum.elim x y ∈ R) (o : ∀ T, On T X → On T Y) : Q X → Q Y := by
    refine fun ⟨T, n, t, x, h⟩ => ⟨T, n + Nat.card ι + Nat.card κ, t, o T x, fun ρ _ e Φ l p c _ => ?_⟩
    obtain ⟨e', d⟩ : ∃ e' : ι ↪ ρ, ∀ i j, e' i ≠ e j := by
      classical
      have := Fintype.ofFinite ι; have := Fintype.ofFinite κ; have := Fintype.ofFinite ρ
      obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := ι) (β := ((Set.range e)ᶜ : Set ρ)) <| by
        simp only [Nat.card_eq_fintype_card] at l; rw [Fintype.card_compl_set, Fintype.card_range]; omega
      exact ⟨f.trans (.subtype _), fun i j h => (f i).2 ⟨j, h.symm⟩⟩
    have : Y.comap (.pull e) = X.comap (.pull e') ⊓ R.comap (.pull (Sum.elim e' e)) ⊔ (⊥ : Ω.Sub κ).comap (.pull e) := by
      refine le_antisymm (fun v m => ?_) (sup_le (fun v m => (eq _).2 ⟨_, m.1, by convert m.2 using 1; simp [← Function.comp_def, Sum.comp_elim]⟩) (comap_mono _ bot_le))
      obtain ⟨x, a, b⟩ := (eq _).1 m
      obtain ⟨w, h⟩ := (e'.injective.sumElim e.injective d).surjective_comp_right (Sum.elim x (v ∘ e))
      have ⟨h₁, h₂⟩ := Sum.elim_eq_iff.1 ((Sum.comp_elim ..).symm.trans h)
      exact mem_sup.2 ⟨w, by simpa [← Function.comp_def, h, h₁, a] using b, v - w,
        by simpa [funext_iff, sub_eq_zero] using h₂.symm, by simp⟩
    have := r (On T)
    rw [‹Y.comap _ = _›, p.packs.pack_sup (.base (by sites)) (.base (by sites)), p.packs.pack_inf]
    exact sup _ _ (inf _ _ (h ρ e' Φ (by omega) p c ‹_›) (const _ (Class.pack _ c (S.const.comap (r _))))) (const _ (Class.pack _ c (S.const.comap (Class.bot _))))
  let 𝒞 : Class Ω :=
    { Mem := Q
      top := ⟨∅, 0, by simp, Class.top _, fun _ _ _ _ _ _ c _ => const _ (Class.pack _ c (S.const.comap S.const.top))⟩
      inf := fun ⟨T, n, t, x, h⟩ ⟨U, m, u, y, k⟩ => ⟨T ∪ U, n + m, t.union u, by sites, fun ρ _ e Φ l p c _ => by
        rw [comap_inf, p.packs.pack_inf]; exact inf _ _ (h ρ e Φ (by omega) p c (by sites)) (k ρ e Φ (by omega) p c (by sites))⟩
      map {_ _ _ _ f _} := image (ker (f.comp .fst - .snd)) (fun _ => by in_class) (by simp [sub_eq_zero]) fun _ => Class.map _
      comap {_ _ _ _ f _} := image (ker (f.comp .snd - .fst)) (fun _ => by in_class) (by simp [sub_eq_zero]) fun _ => Class.comap _ }
  obtain ⟨T, n, t, x, h⟩ : 𝒞 B := by
    refine S.formula_le (fun _ _ X x => ?_) (fun g m => ?_) b
    · obtain ⟨T, t, o⟩ := Site.exists_large (eventually_on X)
      exact ⟨T, 0, t, o, fun _ _ _ _ _ _ c _ => const _ (Class.pack _ c (S.const.comap x))⟩
    have y := member g m
    generalize perm g (S.member m) = Y at y
    obtain ⟨T, t, o⟩ := Site.exists_large (eventually_on Y)
    refine ⟨T, 0, t, o, fun ρ _ e Φ _ p c _ => ?_⟩
    have : Y.comap (.pull e) = Y.pow ρ ⊔ (⊥ : Ω.Sub Unit).comap (.pull e) := by
      refine le_antisymm (fun v m => ?_) (sup_le (fun v m => by simpa using! mem_pow.1 m (e ())) (comap_mono _ bot_le))
      exact mem_sup.2 ⟨fun _ => v (e ()), mem_pow.2 fun _ => by simpa using! m, v - fun _ => v (e ()), by simp [funext_iff], by simp⟩
    rw [this, p.packs.pack_sup (.base (by sites)) (.base (by sites)), p.packs.pack_pow (by sites)]
    exact sup _ _ (by simpa) (const _ (Class.pack _ c (S.const.comap (Class.bot _))))
  obtain ⟨Φ, c, p, o⟩ : ∃ Φ : Ω.Sub (Fin (n + 1) ⊕ Unit), S.const Φ ∧ IsPacking Φ ∧ On Tᶜ Φ := by
    obtain ⟨Φ, p, c⟩ := S.packings (Fin (n + 1))
    obtain ⟨U, u, o⟩ := Site.exists_large (eventually_on Φ)
    obtain ⟨g, d⟩ := Site.exists_disjoint u t
    exact ⟨_, S.const.perm_mem g c, p.perm g, On.compl (On.image o g) d⟩
  have all (s : Finset (Fin (n + 1))) : P (pack Φ (s.inf fun j => B.comap (.pull fun _ => j))) :=
    Finset.inf_induction (p := fun X => P (pack Φ X)) (const _ (Class.pack _ c S.const.top)) (fun _ a _ b => p.packs.pack_inf .. ▸ inf _ _ a b)
      fun j _ => h _ ⟨fun _ => j, fun _ _ _ => rfl⟩ Φ (by simp) p c o
  have e : (Finset.univ.inf fun j : Fin (n + 1) => B.comap (.pull fun _ => j)) = B.pow _ := by ext; simp [Function.comp_def]
  simpa [e, p.packs.pack_pow (R := B) (by sites)] using all .univ

variable (p : Pt k F)

def drift (B : Ω.Sub Unit) : ℝ := exc (p.value ⊤ B) (p.value ⊤ ⊥ ⊔ B)

def Steady (δ : ℝ) (B : Ω.Sub Unit) : Prop := ∀ g, On p.sitesᶜ (perm g B) → drift p (perm g B) ≤ δ * p.mass

variable {p}

theorem Steady.copy (h : Steady p δ B) (g) : Steady p δ (perm g B) := fun f => by simpa only [perm_mul] using h (f * g)
theorem Steady.le (h : Steady p δ B) (o : On p.sitesᶜ B) : drift p B ≤ δ * p.mass := by simpa using h 1 (by simpa)
theorem Steady.mono (h : Steady p δ B) (l : δ ≤ ε) : Steady p ε B := fun g o => (h g o).trans (mul_le_mul_of_nonneg_right l p.mass_pos.le)

theorem steady_of_le (f : F B) (o : On p.sitesᶜ B) (l : drift p B ≤ δ * p.mass) : Steady p δ B := fun g o' => by
  obtain ⟨T, t, b⟩ := Site.exists_large (eventually_on B)
  rw [on_perm] at o'
  obtain ⟨h, fix, e⟩ := Site.exists_glue₂ (T := T ∩ (p.sitesᶜ ∩ g ⁻¹' p.sitesᶜ)) p.countable (t.mono Set.inter_subset_left) 1 g (by grind) (by simp; grind)
  have v {B} (f : F B) : p.value ⊤ (perm h B) = perm h (p.value ⊤ B) := by simpa using p.value_perm k.top f fix
  rw [drift, ← excess_perm₂ h, Hom.map_sup, ← v f, ← v (Class.bot _)] at l
  simpa [drift, On.congr (On.inter b (On.inter o o')) e] using l

theorem Steady.two (x : Steady p δ B) (y : Steady p δ' B') {C} (f : F C) (h : ∀ g, On p.sitesᶜ (perm g B) → On p.sitesᶜ (perm g B') →
    drift p (perm g B) ≤ δ * p.mass → drift p (perm g B') ≤ δ' * p.mass → drift p (perm g C) ≤ ε * p.mass) : Steady p ε C := by
  obtain ⟨T, t, a, b, c⟩ := Site.exists_large ((eventually_on B).and ((eventually_on B').and (eventually_on C)))
  obtain ⟨g, d⟩ := Site.exists_disjoint t p.countable
  have off {B : Ω.Sub Unit} (o : On T B) := On.compl (On.image o g) d
  simpa using (steady_of_le (F.perm_mem g f) (off c) (h g (off a) (off b) (x g (off a)) (y g (off b)))).copy g⁻¹

theorem value_mono (f : F B) (f' : F B') (l : B ≤ B') (o : On p.sitesᶜ B := by sites) : p.value ⊤ B ≤ p.value ⊤ B' :=
  p.value_mono k.top f k.top f' (Class.top _) o le_rfl (by simpa)

theorem excess_values_le_drift (o : On p.sitesᶜ B) (o' : On p.sitesᶜ B') : exc (p.value ⊤ B ⊓ p.value ⊤ B') (p.value ⊤ ⊥ ⊔ B ⊓ B') ≤ drift p B + drift p B' := by
  have := inf_sup_pow (X := B) (X' := B') (Q := p.value ⊤ ⊥) (by apart) (by apart)
  simp only [pow_unit, sup_comm _ (p.value ⊤ ⊥)] at this
  exact this ▸ excess_inf_inf ..

theorem Steady.inf (x : Steady p δ B) (y : Steady p δ' B') (f : F B) (f' : F B') : Steady p (δ + δ') (B ⊓ B') := x.two y (F.inf f f') fun g o o' a b => by
  replace f := F.perm_mem g f; replace f' := F.perm_mem g f'
  rw [Hom.map_inf]
  exact (excess_mono₃ (le_inf (value_mono (F.inf f f') f inf_le_left) (value_mono (F.inf f f') f' inf_le_right)) le_rfl).trans (by linarith [excess_values_le_drift o o'])

theorem excess_part_value_sup_eq_mul (o : On p.sitesᶜ B) : exc p.part (p.value ⊤ ⊥ ⊔ B) = exc p.part (p.value ⊤ ⊥) * exc ⊤ B := by rw [← Cut.excess_inf_sup_of_indep (by apart), inf_top_eq]

theorem abs_rank_le (t : p.Tight) (x : p.Gen ε (sys ⊤ B)) (one : p.Gen ε 1) (o : On p.sitesᶜ B := by sites) :
    |rk p.part - rk (p.value ⊤ B) - exc p.part (p.value ⊤ ⊥) * exc ⊤ B| ≤ 2 * ε * p.mass := by
  have a := x.bounds k.top le_rfl
  have b := Pt.Gen.bounds (N := ⊤) (A := ⊥) one k.top le_rfl
  rw [excess_of_ge₂ (t k.top _), inf_top_eq] at a
  simp only [inf_top_eq, excess_bot₂, rk_top, Nat.card_unique, Nat.cast_one] at b
  have := mul_le_mul_of_nonneg_left ((excess_le_rk₂ ⊤ B).trans (rk_le_one _)) (mul_nonneg x.nonneg p.mass_pos.le)
  exact abs_le.2 ⟨by linarith [mul_le_mul_of_nonneg_right b.1 x.pos.le], by linarith [mul_le_mul_of_nonneg_right b.2 x.pos.le]⟩

theorem abs_drift_le (t : p.Tight) (x : p.Gen ε (sys ⊤ B)) (one : p.Gen ε 1) (o : On p.sitesᶜ B) :
    |drift p B - exc (p.part ⊓ B) (p.value ⊤ B)| ≤ 2 * ε * p.mass := by
  have l := value_mono (p := p) (Class.bot _) x.kernel bot_le
  have u := (t k.top B).trans inf_le_left
  have e : p.part ⊓ (p.value ⊤ ⊥ ⊔ B) = p.value ⊤ ⊥ ⊔ B ⊓ p.part := by rw [inf_comm, sup_inf_assoc_of_le _ (l.trans u)]
  rw [← abs_neg]
  refine le_of_eq_of_le (congrArg _ ?_) (abs_rank_le t x one)
  rw [← excess_part_value_sup_eq_mul o, excess_eq_rank_sub_rank_inf₂ p.part, drift, excess_eq_rank_sub_rank_inf₂ (p.value ⊤ B), ← inf_of_le_left u, inf_assoc, inf_of_le_left u, e, exc]
  have := rk_sup_add_inf (p.value ⊤ B) (p.value ⊤ ⊥ ⊔ B ⊓ p.part)
  rw [show p.value ⊤ B ⊔ (p.value ⊤ ⊥ ⊔ B ⊓ p.part) = p.part ⊓ B ⊔ p.value ⊤ B by order] at this
  linarith

theorem steady_top (l : 0 ≤ ε) : Steady p ε ⊤ := fun g _ => by simpa [drift, excess_eq_zero₂.2] using mul_nonneg l p.mass_pos.le

theorem steady_const (t : p.Tight) (c : k B) (x : p.Gen ε (sys ⊤ B)) (one : p.Gen ε 1) : Steady p (3 * ε) B := fun g o => by
  rw [← sys_perm g, (perm g).map_top] at x
  have := (x.bounds (k.perm_mem g c) le_top).1
  rw [excess_self₃] at this
  linarith [le_of_abs_le (abs_drift_le t x one o), mul_le_mul_of_nonneg_left ((excess_le_rk₂ ⊤ (perm g B)).trans (rk_le_one _)) (mul_nonneg x.nonneg p.mass_pos.le)]

theorem Steady.sup (x : Steady p δ B) (y : Steady p δ' B') (t : p.Tight) (one : p.Gen ε 1) (a : p.Gen ε (sys ⊤ B)) (b : p.Gen ε (sys ⊤ B'))
    (c : p.Gen ε (sys ⊤ (B ⊔ B'))) : Steady p (2 * (δ + δ') + 6 * ε) (B ⊔ B') := x.two y c.kernel fun g o o' u v => by
  rw [← sys_perm g, (perm g).map_top] at a b c
  rw [Hom.map_sup] at c ⊢
  generalize perm g B = X, perm g B' = Y at *
  have i := excess_values_le_drift o o'
  have j := excess_triangle₄ (p.value ⊤ (X ⊔ Y)) (p.value ⊤ X ⊔ p.value ⊤ Y) (p.value ⊤ ⊥ ⊔ (X ⊔ Y))
  have s := excess_sup_sup (p.value ⊤ X) (p.value ⊤ Y) (p.value ⊤ ⊥ ⊔ X) (p.value ⊤ ⊥ ⊔ Y)
  have r := rk_sup_add_inf (p.value ⊤ X) (p.value ⊤ Y)
  rw [← sup_sup_distrib_left] at s
  rw [excess_of_ge₂ (sup_le (value_mono a.kernel c.kernel le_sup_left) (value_mono b.kernel c.kernel le_sup_right))] at j
  have m := rk_mono (inf_le_inf_right (p.value ⊤ ⊥ ⊔ X ⊓ Y) ((inf_le_left (b := p.value ⊤ Y)).trans ((t k.top X).trans inf_le_left)))
  have e := excess_part_value_sup_eq_mul (p := p) (B := X ⊓ Y) (by sites)
  rw [excess_eq_rank_sub_rank_inf₂] at i e
  have a := le_of_abs_le (abs_rank_le t a one); have b := le_of_abs_le (abs_rank_le t b one); have c := neg_le_of_abs_le (abs_rank_le t c one)
  simp only [drift, excess_of_ge₂ le_top] at *
  linarith [congr(exc p.part (p.value ⊤ ⊥) * $(rk_sup_add_inf X Y))]

def Controlled (S : Members Ω) (B : Ω.Sub Unit) : Prop := ∃ (C : ℕ) (s : Finset Member) (𝒳 : Finset (Ω.Sub Unit)), (∀ X ∈ 𝒳, S.Formula X) ∧
    ∀ {Ω' : Lin} [Tensor Ω'] {k F : SubField Ω'} (σ : SitedFieldEmbedding Ω Ω') (p : Pt k F) (δ), (∀ X : Ω.Sub Unit, F (σ X) ∧ (S.const X → k (σ X))) → p.Tight → p.Gen δ 1 →
      (∀ X ∈ 𝒳, X ≠ ⊤ → p.Gen δ (sys ⊤ (σ X))) → (∀ m ∈ s, Steady p δ (σ (S.member m))) → Steady p (C * δ) (σ B)

theorem controlled {S : Members Ω} (b : S.Formula B) : Controlled S B := by
  classical
  refine And.right <| formula_induction S (P := fun B => S.Formula B ∧ Controlled S B) (b := b) (fun C c => ?_) (fun g m => ?_) ?_ ?_
  · refine ⟨S.formula_const c, 3, ∅, {C}, by simpa using S.formula_const c, fun σ p δ h t one x _ => ?_⟩
    obtain rfl | n := eq_or_ne C ⊤
    · simpa using steady_top (by linarith [one.nonneg])
    · exact steady_const t ((h C).2 c) (x C (by simp) n) one
  · exact ⟨S.formula_copy g m, 1, {m}, ∅, by simp, fun σ p δ _ _ _ _ h => by simpa using (h m (by simp)).copy g⟩
  · rintro X Y ⟨x, C, s, 𝒳, f, h⟩ ⟨y, D, s', 𝒴, f', h'⟩
    refine ⟨Class.inf _ x y, C + D, s ∪ s', 𝒳 ∪ 𝒴, Finset.forall_mem_union.2 ⟨f, f'⟩, fun σ p δ m t one a b => ?_⟩
    rw [Finset.forall_mem_union] at a b
    simpa [add_mul] using (h σ p δ m t one a.1 b.1).inf (h' σ p δ m t one a.2 b.2) (m X).1 (m Y).1
  · rintro X Y ⟨x, C, s, 𝒳, f, h⟩ ⟨y, D, s', 𝒴, f', h'⟩
    have z := Class.sup _ x y
    refine ⟨z, 2 * (C + D) + 6, s ∪ s', {X, Y, X ⊔ Y} ∪ (𝒳 ∪ 𝒴), ?_, fun σ p δ m t one a b => ?_⟩
    · simp only [Finset.forall_mem_union]; exact ⟨by simp [x, y, z], f, f'⟩
    have := one.nonneg
    obtain e | n := eq_or_ne (X ⊔ Y) ⊤
    · rw [e, σ.map_top]; exact steady_top (by positivity)
    simp only [Finset.forall_mem_union] at a b
    rw [Hom.map_sup]
    exact ((h σ p δ m t one a.2.1 b.1).sup (h' σ p δ m t one a.2.2 b.2) t one (a.1 X (by simp) (ne_top_of_le_ne_top n le_sup_left))
      (a.1 Y (by simp) (ne_top_of_le_ne_top n le_sup_right)) (by simpa using a.1 _ (by simp) n)).mono (by push_cast; linarith)

end RankTwoForms.Diagonals
