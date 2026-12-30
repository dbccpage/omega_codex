import Gln.GaussianModel.SteinbergRankThree.Lamination.Functions.LinearExpressions

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter Topology MulOpposite Matrix
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P H κ κ' : Type} [Leaf P] {α : Type*} {𝕜 𝕜' : Coef}
  {R R' : ℕ} {t u : ℝ} {a b : Bop K} {z : P}

namespace Jets

variable {J : Jets K P} {Λ : ℕ → σ → Set (κ → P → Cl)}

def jetsAtDeterminingPoints (J : Jets K P) (i : σ) (f : κ → P → Cl) (a : κ × J.jetDeterminingPoints) : J.Idx i → Cl := J.jet i a.2 (f a.1)

theorem exists_pairing_of_test_points {s : κ × J.jetDeterminingPoints → Bop K} (a : Antitone Λ) (n : ∀ R i, ∀ f ∈ Λ R i, ∀ k, IsFn 𝕜 (f k))
    (b : ∀ k R, ∃ t, ∀ᶠ i in σ.𝒰, ∀ f ∈ Λ R i, ∀ z ∈ region P R, ‖f k z‖₊ ≤ size t i) (h : ∀ R, Spanned J.chart (fun i => J.jetsAtDeterminingPoints i '' Λ R i) s) :
    ∃ (𝔉 : Filter (σ × (κ → P → Cl))) (p : J.Pairing 𝔉), (∀ k, IsBounded 𝔉 (·.2 k)) ∧
      (∀ k (y : J.jetDeterminingPoints), p.Rel (fun x => J.jetMap x.1 y (x.2 k)) (s (k, y))) ∧ ∀ R, ∀ᶠ x in 𝔉, x.2 ∈ Λ R x.1 := by
  let 𝔉 : Filter (σ × (κ → P → Cl)) := comap Prod.fst σ.𝒰 ⊓ ⨅ R, 𝓟 {x | x.2 ∈ Λ R x.1}
  have k (R) : ∀ᶠ x in 𝔉, x.2 ∈ Λ R x.1 := mem_inf_of_right (mem_iInf_of_mem R (mem_principal_self _))
  obtain ⟨p, h⟩ := J.exists_pairing (𝔉 := 𝔉) (tendsto_comap.mono_left inf_le_left) (fun x (a : κ × J.jetDeterminingPoints) => J.jetMap x.1 a.2 (x.2 a.1)) s fun Y m => by
    have d : Antitone fun R => {x : σ × (κ → P → Cl) | x.2 ∈ Λ R x.1} := fun _ _ l x m => a l x.1 m
    obtain ⟨⟨I, R⟩, ⟨m, -⟩, l⟩ := (((basis_sets _).comap _).inf (hasBasis_iInf_principal d.directed_ge)).mem_iff.1 m
    refine (h R).mono (eventually_of_mem m fun i m => ?_)
    rintro _ ⟨f, k, rfl⟩
    exact ⟨f, l ⟨m, k⟩, funext fun _ => J.jetMap_eq (n R i f k _) ..⟩
  exact ⟨𝔉, p, fun j => ⟨𝕜, fun R => let ⟨t, b⟩ := b j R; ⟨t, by filter_upwards [p.pull b, k R] with x b m using ⟨n _ _ _ m j, b _ m⟩⟩⟩, fun k y => h (k, y), k⟩

end Jets

namespace Cuts

open Jets

variable [TopologicalSpace H] [MeasureTheory.MeasureSpace H] [OpensMeasurableSpace H] {L : Cuts K P H} {τ : σ → H → P → ℝ≥0}

section

variable [Finite κ] {s : κ → L.Fun} {ρ : κ → σ → H → P → ℝ≥0}

private theorem pairing_on (w : ∀ k, IsWeight (ρ k)) (l : ∀ k, L.LeOver 𝕜 (s k) (ρ k)) (R) : ∀ᶠ Z in L.fine, ∃ (𝔉 : Filter (σ × (κ → P → Cl))) (p : L.Pairing 𝔉),
    (∀ k, p.Like (·.2 k) (L.only Z.set (s k))) ∧ ∀ᶠ x in 𝔉, ∀ k, x.2 k ∈ Sec 𝕜 (region P R) (ρ k x.1 Z.pt) := by
  filter_upwards [eventually_all.2 fun k => fine_weight (w k) R] with Z e
  obtain ⟨𝔉, p, b, r, k⟩ := exists_pairing_of_test_points (J := L.toJets) (Λ := fun R i => {f | ∃ g ∈ Z.set, ∀ k, f k ∈ Sec 𝕜 (region P R) (ρ k i g)})
    (s := fun a => L.cut Z.set * s a.1 a.2) (fun _ _ l i f ⟨g, m, h⟩ => ⟨g, m, fun k => Sec_mono (region_mono l) (by simp) (h k)⟩)
    (fun _ _ _ ⟨_, _, h⟩ k => (h k).1)
    (fun k R => ((w k).eventually_le R L.bounded).exists.imp fun t l => l.mono fun i l f ⟨g, m, h⟩ z r =>
      ((h k).2 z r).trans (l g (subset_closure (Z.subset m)) z r))
    fun R => spanned_of_fine Z.measurable <| (eventually_all.2 fun k => (l k).fine (w k) R).mono fun Y h l => by
      simp only [← only_apply]
      exact Spanned.comp (Lies.pi h fun _ _ => zero_mem _) (fun a : κ × L.jetDeterminingPoints => (a.1, a.2))
        (.of_forall fun i => Set.forall_mem_image.2 fun f m => ⟨f, ⟨_, l Y.mem, m⟩, rfl⟩)
  exact ⟨𝔉, p, fun k => p.like_of_rel_test_points (b k) fun y m => by rw [only_apply]; exact r k ⟨y, m⟩,
    (k R).mono fun x ⟨g, m, h⟩ k => (Sec_congr (e k _ g m)).le (h k)⟩

private theorem lies_finite [Finite κ'] {Φ : κ' → (κ → L.Fun) → L.Fun} {A : κ' → σ → H → (κ → P → Cl) → P → Cl} (m : ∀ n, L.Models (Φ n) (A n))
    (w : ∀ k, IsWeight (ρ k)) (l : ∀ k, L.LeOver 𝕜 (s k) (ρ k)) {τ : κ' → σ → H → P → ℝ≥0} (w' : ∀ n, IsWeight (τ n)) (l' : ∀ n, L.LeOver 𝕜 (Φ n s) (τ n))
    (k : ∀ n, ∀ᶠ i in σ.𝒰, ∀ g f, (∀ k, IsFn 𝕜 (f k)) → IsFn 𝕜 (A n i g f)) (R t) :
    ∀ᶠ Z in L.fine, L.Lies (fun i => {f | (∀ k, f k ∈ Sec 𝕜 (region P R) (ρ k i Z.pt)) ∧ ∀ n, ∀ z ∈ region P R, ‖A n i Z.pt f z‖₊ ≤ τ n i Z.pt z ⊔ size t i})
      fun k => L.only Z.set (s k) := by
  have := Fintype.ofFinite κ'
  obtain ⟨R', e, b⟩ := ((eventually_ge_atTop R).and (eventually_all.2 fun n => (m n).moderate (R + 1))).exists
  obtain ⟨u, c⟩ := (eventually_all.2 fun k => (w k).eventually_le R' L.bounded).exists
  choose B hB using fun n => (m n).exists_linearMap
  replace hB := eventually_all.2 hB
  filter_upwards [pairing_on w l R', eventually_all.2 fun n => (m n).like, eventually_all.2 fun n => (l' n).fine (w' n) (R + 1)] with Z ⟨𝔉, p, h, r⟩ a d
  have g := subset_closure (Z.subset Z.mem)
  let T (i) : (κ → P → Cl) →ₗ[Cl] κ ⊕ κ' → P → Cl := .pi (Sum.elim .proj (B · i Z.pt))
  let M (i) := (Submodule.pi .univ fun k => Sec 𝕜 (region P R') (ρ k i Z.pt)).map ((T i).restrictScalars 𝕜.int)
  have : L.Lies (M ·) fun k => L.only Z.set (Sum.elim s (Φ · s) k) :=
    p.lies (F := fun k x => Sum.elim x.2 (A · x.1 Z.pt x.2) k) (Sum.rec h fun n => a n _ _ p _ s h) <| by
      filter_upwards [r, p.pull hB] with x r e
      exact ⟨x.2, fun k _ => r k, funext (Sum.rec (fun _ => rfl) fun n => e n 𝕜 _ _ fun k => (r k).1)⟩
  refine ((this.inter ?_ .univ .inr (fun _ => R) (τ · · Z.pt) (fun _ => t) (fun n _ => ?_) fun n _ => d n).comp Sum.inl).mono ?_
  · filter_upwards [hB, eventually_all.2 k] with i e k; rintro _ ⟨f, m, rfl⟩
    have a (k) := (m k trivial).1
    exact Sum.rec a fun n => show IsFn 𝕜 (B n i Z.pt f) from e n 𝕜 _ f a ▸ k n _ f a
  · refine (((w' n).eventually_le (R + 1) L.bounded).and (b n u)).exists.imp fun v h => ?_
    filter_upwards [h.1, h.2, hB, eventually_all.2 c] with i a b e c z r
    refine ⟨a _ g z r, ?_⟩; rintro _ ⟨f, m, rfl⟩
    change ‖B n i Z.pt f z‖₊ ≤ _
    rw [e n 𝕜 _ f fun k => (m k trivial).1]; exact b 𝕜 _ f (fun k => Sec_mono le_rfl (c k _ g) (m k trivial)) z r
  · filter_upwards [hB] with i b; rintro _ ⟨_, ⟨⟨f, m, rfl⟩, h⟩, rfl⟩
    exact ⟨fun k => Sec_mono (region_mono e) (by simp) (m k trivial), fun n => (b n 𝕜 _ f fun k => (m k trivial).1) ▸ (h n (by simp)).2⟩

theorem lies_of_shadow (w : ∀ k, IsWeight (ρ k)) (l : ∀ k, L.LeOver 𝕜 (s k) (ρ k)) {Λ : σ → H → Set (κ → P → Cl)}
    (h : ∀ᶠ x in L.shadow 𝕜 s ρ, ∀ᶠ i in σ.𝒰, x.f i ∈ Λ i (x.g i)) : ∀ᶠ Z in L.fine, L.Lies (Λ · Z.pt) fun k => L.only Z.set (s k) := by
  rw [shadow, inf_comm, eventually_inf_principal] at h
  obtain ⟨S, g, c, h⟩ := mem_countableGenerate_iff.1 h
  choose Φ A τ m k w' l' e using fun n : S => g n.2
  have := c.to_subtype
  obtain ⟨E, d⟩ := exists_finset_of_sequences (α := Finset S × ℕ) (D := fun x : H × (κ → P → Cl) => x.1 ∈ L.window ∧ ∀ k, IsFn 𝕜 (x.2 k))
    (let ⟨g, m⟩ := L.nonempty; ⟨(g, 0), m, fun _ => isFn_zero⟩) (Q := fun i x => x.2 ∈ Λ i x.1)
    (C := fun p i x => (∀ k, x.2 k ∈ Sec 𝕜 (region P p.2) (ρ k i x.1)) ∧ ∀ n ∈ p.1, ∀ z ∈ region P p.2, ‖A n i x.1 x.2 z‖₊ ≤ τ n i x.1 z ⊔ size (-p.2) i)
    fun x d c => @h ⟨fun i => (x i).1, fun i => (x i).2⟩ (fun X n => (e ⟨X, n⟩).ge fun R t => (c ({⟨X, n⟩}, R ⊔ ⌈-t⌉₊)).mono fun i c z r =>
        (c.2 _ (by simp) z (region_mono le_sup_left r)).trans (sup_le_sup_left (size_mono (neg_le.1 (Nat.ceil_le.1 le_sup_right))) _))
      ⟨fun i => (d i).1, fun i => (d i).2, fun k R => (c (∅, R)).mono fun _ c => c.1 k⟩
  obtain ⟨⟨F, R⟩, b⟩ := E.exists_le
  refine (lies_finite (κ' := F) (m ·) w l (w' ·) (l' ·) (k ·) R (-R)).mono fun Z h => h.mono (d.mono fun i d f a => ?_)
  exact d (Z.pt, f) ⟨Z.subset Z.mem, fun k => (a.1 k).1⟩ fun p m => ⟨fun k => Sec_mono (region_mono (b p m).2) (by simp) (a.1 k), fun n k z r =>
    (a.2 ⟨n, (b p m).1 k⟩ z (region_mono (b p m).2 r)).trans (sup_le_sup_left (by simpa using (b p m).2) _)⟩

variable {Φ : (κ → L.Fun) → L.Fun} {A : σ → H → (κ → P → Cl) → P → Cl}

theorem Models.fine_in (m : L.Models Φ A) (w : ∀ k, IsWeight (ρ k)) (l : ∀ k, L.LeOver 𝕜 (s k) (ρ k)) {Λ : σ → H → Set (P → Cl)}
    (h : ∀ᶠ x in L.shadow 𝕜 s ρ, ∀ᶠ i in σ.𝒰, A i (x.g i) (x.f i) ∈ Λ i (x.g i)) :
    ∀ᶠ Z in L.fine, L.In (fun i => {f | ∃ g ∈ Z.set, f ∈ Λ i g}) (L.only Z.set (Φ s)) := by
  filter_upwards [m.fine, m.like] with Z e a
  let Y (R i g) := {f : κ → P → Cl | A i g f ∈ Λ i g ∧ ∀ k, f k ∈ Sec 𝕜 (region P R) (ρ k i g)}
  have (R : ℕ) := lies_of_shadow (Λ := Y R) w l (by filter_upwards [h, L.shadow_obeys 𝕜 s ρ] with x h k using h.and (eventually_all.2 (k.2.2 · R)))
  obtain ⟨𝔉, p, b, r, k⟩ := exists_pairing_of_test_points (J := L.toJets) (Λ := fun R i => {f | ∃ g ∈ Z.set, f ∈ Y R i g})
    (s := fun a => L.cut Z.set * s a.1 a.2) (fun _ _ l i f ⟨g, m, a, h⟩ => ⟨g, m, a, fun k => Sec_mono (region_mono l) (by simp) (h k)⟩)
    (fun _ _ _ ⟨_, _, _, h⟩ k => (h k).1)
    (fun k R => ((w k).eventually_le R L.bounded).exists.imp fun t l => l.mono fun i l f ⟨g, m, _, h⟩ z r =>
      ((h k).2 z r).trans (l g (subset_closure (Z.subset m)) z r))
    fun R => spanned_of_fine Z.measurable <| (this R).mono fun Y h l => by
      simp only [← only_apply]
      exact Spanned.comp h (fun a : κ × L.jetDeterminingPoints => (a.1, a.2)) (.of_forall fun i => Set.forall_mem_image.2 fun f m => ⟨f, ⟨_, l Y.mem, m⟩, rfl⟩)
  exact (a _ _ p (·.2) s fun k => p.like_of_rel_test_points (b k) fun y m => by rw [only_apply]; exact r k ⟨y, m⟩).isIn
    ((k 0).mono fun x ⟨g, m, h, _⟩ => ⟨g, m, e g m .. ▸ h⟩)

theorem Models.isIn (m : L.Models Φ A) (w : ∀ k, IsWeight (ρ k)) (l : ∀ k, L.LeOver 𝕜 (s k) (ρ k)) (e : ∀ k, L.only .univ (s k) = s k)
    {Λ : σ → Set (P → Cl)} (h : ∀ᶠ x in L.shadow 𝕜 s ρ, ∀ᶠ i in σ.𝒰, A i (x.g i) (x.f i) ∈ Λ i) : L.In Λ (Φ s) := by
  rw [← m.in_label e, coe_only]
  exact spanned_of_fine .univ <| (m.fine_in (Λ := fun i _ => Λ i) w l h).mono fun Z h _ =>
    by rw [← coe_only]; exact h.mono (.of_forall fun _ _ ⟨_, _, m⟩ => m)

theorem Models.leOver (m : L.Models Φ A) (w : ∀ k, IsWeight (ρ k)) (l : ∀ k, L.LeOver 𝕜 (s k) (ρ k))
    (h : ∀ᶠ x in L.shadow 𝕜 s ρ, ∀ R, ∀ ε > 0, ∀ᶠ i in σ.𝒰, A i (x.g i) (x.f i) ∈ Sec 𝕜' (region P R) fun z => size ε i * τ i (x.g i) z) :
    L.LeOver 𝕜' (Φ s) τ := .of_forall_pos fun ε p R _ _ n k => spanned_of_fine n <|
  (m.fine_in (Λ := fun i g => Sec 𝕜' (region P R) fun z => size ε i * τ i g z) w l (h.mono fun _ h => h R ε p)).mono fun Z h l =>
    by rw [← coe_only]; exact h.mono (k.mono fun _ k _ ⟨g, m, h⟩ => Sec_mono le_rfl (k g ⟨l m, Z.subset m⟩) h)

theorem Models.le (m : L.Models Φ A) (w : ∀ k, IsWeight (ρ k)) (l : ∀ k, L.Le (s k) (ρ k))
    (h : ∀ᶠ 𝕜 in atTop, ∀ᶠ x in L.shadow 𝕜 s ρ, ∀ R, ∀ ε > 0, ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, ‖A i (x.g i) (x.f i) z‖₊ ≤ size ε i * τ i (x.g i) z) :
    L.Le (Φ s) τ := by
  obtain ⟨𝕜, h, n, k⟩ := (h.and (m.isFn.and (eventually_all.2 fun k => (l k).eventually))).exists
  refine ⟨m.in_label fun k => (l k).1, 𝕜, m.leOver w k ?_⟩
  filter_upwards [h, L.shadow_obeys 𝕜 s ρ] with x h k R ε p using (n.mono fun i n => n _ _ (k.2.1 i)).and (h R ε p)

theorem Models.eq_zero (m : L.Models Φ A) (w : ∀ k, IsWeight (ρ k)) (l : ∀ k, L.Le (s k) (ρ k))
    (h : ∀ᶠ 𝕜 in atTop, ∀ᶠ x in L.shadow 𝕜 s ρ, IsNull fun i => A i (x.g i) (x.f i)) : Φ s = 0 :=
  eq_zero_of_le (.const 1) fun t => m.le w l (h.mono fun _ h => h.mono fun _ h R ε _ => by simpa [size_add] using h R (ε + t))

end

variable {s : L.Fun} {ρ : σ → H → P → ℝ≥0} {A : σ → (P → Cl) → P → Cl} {f : σ → P → Cl}

namespace LeOver

theorem app (h : L.LeOver 𝕜 s ρ) (w : IsWeight ρ) (o : IsOper A)
    (l : ∀ R, ∀ ε > 0, ∃ R', ∀ᶠ i in σ.𝒰, ∀ g ∈ L.window, ∀ f ∈ Sec 𝕜 (region P R') (ρ i g), A i f ∈ Sec 𝕜' (region P R) fun z => size ε i * τ i g z) :
    L.LeOver 𝕜' (L.app A s) τ :=
  ((Models.var ()).app o).leOver (s := fun _ => s) (fun _ => w) (fun _ => h) <| (L.shadow_obeys ..).mono fun _ k R ε p =>
    let ⟨R', l⟩ := l R ε p; (l.and (k.2.2 () R')).mono fun i h => h.1 _ (k.1 i) _ h.2

theorem mul (h : L.LeOver 𝕜 s ρ) (w : IsWeight ρ) (m : IsMult f) (k : ∀ᶠ i in σ.𝒰, IsFn 𝕜 (f i)) :
    L.LeOver 𝕜 (L.mul f s) fun i g z => ‖f i z‖₊ * ρ i g z :=
  h.app w m.isOper fun R _ p => ⟨R, k.mono fun i k g _ v a => ⟨k.mul a.1, fun z r => by dsimp only; grw [← one_le_size.2 p.le, ← a.2 z r]; simp⟩⟩

theorem iInf {μ : α → σ → H → P → ℝ≥0} (h : L.LeOver 𝕜 s ρ) (k : ∀ n, L.LeOver 𝕜 s (μ n)) (w : IsWeight ρ) (m : ∀ n, IsMetric (μ n))
    (l : ∀ R, ∃ F : Finset α, ∀ᶠ i in σ.𝒰, ∀ g ∈ L.window, ∀ z ∈ region P R, ρ i g z ≤ τ i g z ∨ ∃ n ∈ F, μ n i g z ≤ τ i g z) :
    L.LeOver 𝕜 s τ := of_fine fun R => by
  obtain ⟨F, l⟩ := l R
  refine (lies_of_shadow (s := fun _ => s) (Λ := fun i g => {f | f () ∈ Sec 𝕜 (region P R) (τ i g)}) (fun _ => w) (fun _ => h) ?_).mono fun Z h =>
    (h.apply ()).mono (.of_forall fun _ => Set.forall_mem_image.2 fun _ m => m)
  filter_upwards [L.shadow_obeys .., F.eventually_all.2 fun n _ =>
    (Models.var ()).bound_over (s := fun _ => s) (ρ := fun _ => ρ) (k n) (m n) (.of_forall fun _ _ _ h => h _)] with x a b
  filter_upwards [l, a.2.2 () R, F.eventually_all.2 fun n m => b n m R] with i l c b
  exact ⟨c.1, fun z r => (l _ (a.1 i) z r).elim (c.2 z r).trans fun ⟨n, m, l⟩ => ((b n m).2 z r).trans l⟩

theorem inf (h : L.LeOver 𝕜 s ρ) (k : L.LeOver 𝕜 s τ) (w : IsWeight ρ) (m : IsMetric τ) : L.LeOver 𝕜 s (ρ ⊓ τ) :=
  h.iInf (fun _ => k) w (fun _ => m) fun _ => ⟨{()}, by simp [le_total]⟩

end LeOver

namespace Le

theorem app (h : L.Le s ρ) (w : IsWeight ρ) (o : IsOper A) (l : ∀ᶠ 𝕜 in atTop, ∀ R, ∀ ε > 0, ∃ R', ∀ᶠ i in σ.𝒰, ∀ g ∈ L.window,
    ∀ f ∈ Sec 𝕜 (region P R') (ρ i g), ∀ z ∈ region P R, ‖A i f z‖₊ ≤ size ε i * τ i g z) : L.Le (L.app A s) τ :=
  ((Models.var ()).app o).le (s := fun _ => s) (fun _ => w) (fun _ => h) <| l.mono fun _ l => (L.shadow_obeys ..).mono fun _ k R ε p =>
    let ⟨R', l⟩ := l R ε p; (l.and (k.2.2 () R')).mono fun i h => h.1 _ (k.1 i) _ h.2

theorem of_sec (h : L.Le s ρ) (w : IsWeight ρ) (l : ∀ᶠ 𝕜 in atTop, ∀ R, ∀ ε > 0, ∃ R', ∀ᶠ i in σ.𝒰, ∀ g ∈ L.window,
    ∀ f ∈ Sec 𝕜 (region P R') (ρ i g), ∀ z ∈ region P R, ‖f z‖₊ ≤ size ε i * τ i g z) : L.Le s τ := by simpa using h.app w .id l

theorem mul (h : L.Le s ρ) (w : IsWeight ρ) (m : IsMult f) : L.Le (L.mul f s) fun i g z => ‖f i z‖₊ * ρ i g z :=
  ⟨by rw [only_mul _ m, h.1], (h.eventually.and m.eventually_isFn).exists.imp fun _ h => h.1.mul w m h.2⟩

theorem inf (h : L.Le s ρ) (k : L.Le s τ) (w : IsWeight ρ) (m : IsMetric τ) : L.Le s (ρ ⊓ τ) :=
  ⟨h.1, (h.eventually.and k.eventually).exists.imp fun _ h => h.1.inf h.2 w m⟩

end Le

end Cuts

end SteinbergRankThree.Lam
