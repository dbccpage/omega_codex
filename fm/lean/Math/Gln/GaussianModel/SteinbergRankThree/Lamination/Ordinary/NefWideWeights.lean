import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.WeightsMetrics

noncomputable section

namespace SteinbergRankThree.Lam

open Maass Half Filter Topology Set Function
open scoped NNReal

variable [Datum] {σ : Scale} {H H' P Q : Type} [Leaf P] [Leaf Q] [TopologicalSpace H] [MeasurableSpace H] [TopologicalSpace H'] [MeasurableSpace H']
  {ρ τ : σ → H → P → ℝ≥0} {ω : P → ℝ≥0} {𝕜 : Coef} {n : σ → ℕ} {C Z : Set H} {α : Type*} {ε : ℝ}

namespace NefSeq

variable {Y : Set P} {ρ τ : σ → P → ℝ≥0}

protected theorem const (h : NefOn 𝕜 Y ω) : NefSeq 𝕜 Y fun _ : σ => ω := by simpa using power (σ := σ) h (.const 1)

protected theorem prod {s : Finset α} {ρ : α → σ → P → ℝ≥0} (h : ∀ a ∈ s, NefSeq 𝕜 Y (ρ a)) : NefSeq 𝕜 Y fun i z => ∏ a ∈ s, ρ a i z := by
  simpa only [Finset.prod_fn] using s.prod_induction ρ (NefSeq 𝕜 Y) (fun _ _ => .mul) (.const .one) h

protected theorem comp (h : NefSeq 𝕜 Y ρ) {𝕜'} (l : 𝕜 ≤ 𝕜') {φ : Q → P} (k : IsFn 𝕜' φ) {Z} (m : MapsTo φ Z Y) : NefSeq 𝕜' Z fun i z => ρ i (φ z) := by
  induction h with
  | power h c => exact power ((h.mono l).comp k m) c
  | mul _ _ a b => exact a.mul b
  | congr _ e a => exact a.congr (e.mono fun _ e _ h => e (m h))

theorem mono (h : NefSeq 𝕜 Y ρ) {𝕜'} (l : 𝕜 ≤ 𝕜') : NefSeq 𝕜' Y ρ := h.comp l isFn_id (mapsTo_id _)

theorem out (h : NefSeq 𝕜 Y ρ) : ∃ 𝓡 : Finset (P → ℝ≥0), (∀ τ ∈ 𝓡, NefOn 𝕜 Y τ) ∧
    ∀ᶠ i in σ.𝒰, ∃ τ ∈ Submonoid.closure (𝓡 : Set (P → ℝ≥0)), EqOn (ρ i) τ Y := by
  classical
  induction h with
  | @power τ n h c => exact ⟨{τ}, by simpa, .of_forall fun i => ⟨τ ^ n i, pow_mem (Submonoid.subset_closure (by simp)) _, eqOn_refl _ _⟩⟩
  | mul _ _ a b =>
    obtain ⟨⟨S, s, a⟩, T, t, b⟩ := And.intro a b
    refine ⟨S ∪ T, Finset.forall_mem_union.2 ⟨s, t⟩, ?_⟩
    filter_upwards [a, b] with i ⟨x, a, c⟩ ⟨y, b, d⟩
    exact ⟨x * y, mul_mem (Submonoid.closure_mono (by simp) a) (Submonoid.closure_mono (by simp) b), fun z m => congrArg₂ (· * ·) (c m) (d m)⟩
  | congr _ e a => exact a.imp fun _ h => ⟨h.1, by filter_upwards [h.2, e] with i ⟨x, a, b⟩ e using ⟨x, a, e.symm.trans b⟩⟩

theorem nefOn (h : NefSeq 𝕜 Y ρ) : ∀ᶠ i in σ.𝒰, NefOn 𝕜 Y (ρ i) :=
  let ⟨_, a, b⟩ := h.out; b.mono fun _ ⟨_, m, e⟩ => (NefOn.of_closure a m).congr e.symm

theorem schwarz {R} (a : NefSeq 𝕜 (region P R) ρ) (b : NefSeq 𝕜 (region P R) τ) : ∃ t, ∀ᶠ i in σ.𝒰, ∀ B ε : ℝ≥0,
    ∀ f ∈ Sec 𝕜 (region P R) fun z => B * (τ i z * ρ i z), (∀ z ∈ region P R, ‖f z‖₊ ≤ ε * τ i z) →
      ∀ z ∈ region P R, ‖f z‖₊ ≤ ε * size t i * (τ i z * ρ i z) := by
  classical
  induction a generalizing τ with
  | @power ρ n h c =>
    obtain ⟨S, s, b⟩ := b.out
    obtain ⟨C, k⟩ := (domain_region 𝕜 R).schwarz (𝓡 := insert ρ S) (by simpa [h])
    refine (c.pow_le_size C).imp fun t l => ?_
    filter_upwards [l, b] with i l ⟨x, a, e⟩ B ε f u v z m
    grw [← l, e m]
    exact (k x (Submonoid.closure_mono (by simp) a) ρ (by simp) (n i) B ε
      ⟨⟨u.1, fun z m => by simpa [e m] using u.2 z m⟩, u.1, fun z m => by simpa [e m] using v z m⟩).2 z m
  | mul x y k l =>
    obtain ⟨⟨s, k⟩, t, l⟩ := And.intro (k b) (l (b.mul x))
    refine ⟨s + t, ?_⟩
    filter_upwards [k, l, y.nefOn] with i k l y B ε f u v
    obtain ⟨c, y⟩ := exists_nef_le y
    simpa only [size_add, mul_assoc] using l B _ f (by simpa only [mul_assoc] using u)
      (k (B * c) ε f ⟨u.1, fun z m => (u.2 z m).trans (by dsimp only; grw [y z m]; exact le_of_eq (by ring))⟩ v)
  | congr _ e a =>
    refine (a b).imp fun t a => ?_
    filter_upwards [a, e] with i a e B ε f u v z m
    exact e m ▸ a B ε f ⟨u.1, fun z m => by simpa [e m] using u.2 z m⟩ v z m

end NefSeq

theorem IsWeight.isNef {τ : H → P → ℝ≥0} (w : IsWeight fun _ : σ => τ) (h : ∀ g, Nef 𝕜 (τ g)) : IsNef fun _ : σ => τ := ⟨w, 𝕜, fun R g => .const (h g R)⟩

theorem _root_.SteinbergRankThree.Half.Nef.isNef (h : Nef 𝕜 ω) : IsNef fun (_ : σ) (_ : H) => ω := h.isWeight.isNef fun _ => h

theorem _root_.SteinbergRankThree.Half.Ample.isNef (h : Ample ω) : IsNef fun (_ : σ) (_ : H) => ω := (h.nef ⊥).isNef

namespace IsNef

theorem eventually_seq (h : IsNef ρ) : ∀ᶠ 𝕜 : Coef in atTop, ∀ R g, NefSeq 𝕜 (region P R) (ρ · g) :=
  let ⟨𝕜, h⟩ := h.seq; (eventually_ge_atTop 𝕜).mono fun _ l R g => (h R g).mono l

theorem out (h : IsNef ρ) : ∃ 𝕜, ∀ R g, ∃ 𝓡 : Finset (P → ℝ≥0), (∀ τ ∈ 𝓡, NefOn 𝕜 (region P R) τ) ∧
    ∀ᶠ i in σ.𝒰, ∃ τ ∈ Submonoid.closure (𝓡 : Set (P → ℝ≥0)), EqOn (ρ i g) τ (region P R) := h.seq.imp fun _ h R g => (h R g).out

theorem nef {τ : H → P → ℝ≥0} (h : IsNef fun _ : σ => τ) : ∀ᶠ 𝕜 : Coef in atTop, ∀ g, Nef 𝕜 (τ g) :=
  h.eventually_seq.mono fun _ h g R => eventually_const.1 (h R g).nefOn

theorem schwarz (h : IsNef ρ) : ∀ᶠ 𝕜 : Coef in atTop, ∀ R C, IsCompact C → ∃ t, ∀ᶠ i in σ.𝒰, ∀ g ∈ C, ∀ B ε : ℝ≥0,
    ∀ f ∈ Sec 𝕜 (region P R) fun z => B * ρ i g z, (∀ z ∈ region P R, ‖f z‖₊ ≤ ε) → ∀ z ∈ region P R, ‖f z‖₊ ≤ ε * size t i * ρ i g z := by
  filter_upwards [h.eventually_seq] with 𝕜 k R C c
  let p (t i g) := ∀ B ε : ℝ≥0, ∀ f ∈ Sec 𝕜 (region P R) fun z => B * ρ i g z, (∀ z ∈ region P R, ‖f z‖₊ ≤ ε) →
    ∀ z ∈ region P R, ‖f z‖₊ ≤ ε * size t i * ρ i g z
  have e {t i g g'} (e : ∀ i, EqOn (ρ i g) (ρ i g') (region P R)) (a : p t i g) : p t i g' :=
    fun B ε f u v z m => e i m ▸ a B ε f ⟨u.1, fun z m => by simpa [e i m] using u.2 z m⟩ v z m
  have : ∀ᶠ t in atTop, ∀ g ∈ C, ∀ᶠ i in σ.𝒰, p t i g := h.uniform R c le_rfl (fun _ _ _ k h => h.mono fun _ => e k) fun g _ => by
    obtain ⟨t, h⟩ := (k R g).schwarz (.const .one)
    simp only [Pi.one_apply, one_mul, mul_one] at h
    exact (eventually_ge_atTop t).mono fun _ l => h.mono fun i h B ε f u v z m => by grw [h B ε f u v z m, l]
  exact this.exists.imp fun t => h.uniform R c le_rfl (p := p t) fun _ _ _ => e

protected theorem eventually (h : IsNef ρ) : ∀ᶠ 𝕜 : Coef in atTop, ∀ R C, IsCompact C → ∃ 𝓡 : Finset (P → ℝ≥0), (∀ τ ∈ 𝓡, NefOn 𝕜 (region P R) τ) ∧
    ∀ᶠ i in σ.𝒰, ∀ g ∈ C, ∃ τ ∈ Submonoid.closure (𝓡 : Set (P → ℝ≥0)), EqOn (ρ i g) τ (region P R) := by
  classical
  filter_upwards [h.eventually_seq] with 𝕜 k R C c
  let p (S : Finset (P → ℝ≥0)) (i g) := ∃ τ ∈ Submonoid.closure (S.filter (NefOn 𝕜 (region P R)) : Set (P → ℝ≥0)), EqOn (ρ i g) τ (region P R)
  have e {S i g g'} (e : ∀ i, EqOn (ρ i g) (ρ i g') (region P R)) : p S i g → p S i g' := fun ⟨τ, a, b⟩ => ⟨τ, a, (e i).symm.trans b⟩
  have : ∀ᶠ S in atTop, ∀ g ∈ C, ∀ᶠ i in σ.𝒰, p S i g := h.uniform R c le_rfl (fun _ _ _ k h => h.mono fun _ => e k) fun g _ =>
    let ⟨S, a, b⟩ := (k R g).out
    (eventually_ge_atTop S).mono fun _ l => b.mono fun _ ⟨τ, m, e⟩ => ⟨τ, Submonoid.closure_mono (fun τ m => Finset.mem_filter.2 ⟨l m, a τ m⟩) m, e⟩
  obtain ⟨S, k⟩ := this.exists
  exact ⟨_, by simp, h.uniform R c le_rfl (p := p S) (fun _ _ _ => e) k⟩

protected theorem congr (h : IsNef ρ) (w : IsWeight τ) (e : ∀ R g, ∀ᶠ i in σ.𝒰, EqOn (ρ i g) (τ i g) (region P R)) : IsNef τ :=
  ⟨w, h.seq.imp fun _ h R g => (h R g).congr (e R g)⟩

protected theorem one : IsNef fun (_ : σ) (_ : H) (_ : P) => 1 := (Nef.one (𝕜 := ⊥)).isNef

protected theorem ell : IsNef fun (_ : σ) (_ : H) (_ : P) => ℓ := by simpa using (Nef.ell (𝕜 := ⊥) (P := P) 1).isNef (σ := σ) (H := H)

theorem inv_ell : IsNef fun (_ : σ) (_ : H) (_ : P) => (ℓ : ℝ≥0)⁻¹ := by simpa using (Nef.ell (𝕜 := ⊥) (P := P) (-1)).isNef (σ := σ) (H := H)

protected theorem nnnorm {f : P → Cl} (h : IsMult fun _ : σ => f) : IsNef fun (_ : σ) (_ : H) z => ‖f z‖₊ :=
  h.isFn.elim fun _ h => (eventually_const.1 h).nef.isNef

protected theorem mul (a : IsNef ρ) (b : IsNef τ) : IsNef fun i g z => ρ i g z * τ i g z :=
  ⟨a.1.mul b.1, (a.eventually_seq.and b.eventually_seq).exists.imp fun _ h R g => (h.1 R g).mul (h.2 R g)⟩

protected theorem sup {ρ τ : H → P → ℝ≥0} (a : IsNef fun _ : σ => ρ) (b : IsNef fun _ : σ => τ) : IsNef fun (_ : σ) g z => ρ g z ⊔ τ g z :=
  (a.nef.and b.nef).exists.elim fun _ h => (a.1.sup b.1).isNef fun g => (h.1 g).sup (h.2 g)

protected theorem pow (a : IsNef ρ) (n : ℕ) : IsNef fun i g z => ρ i g z ^ n :=
  ⟨a.1.pow n, a.seq.imp fun _ h R g => by simpa using NefSeq.prod (s := .range n) fun _ _ => h R g⟩

theorem power {τ : H → P → ℝ≥0} (a : IsNef fun _ : σ => τ) (c : IsCount n) : IsNef fun i g z => τ g z ^ n i :=
  ⟨a.1.power c, a.nef.exists.imp fun _ h R g => .power (h g R) c⟩

theorem profile {τ : H → P → ℝ≥0} (a : IsNef fun _ : σ => τ) {p : H → ℝ} (s : IsStep p) : IsNef fun (i : σ) g z => τ g z ^ expo (p g) i :=
  ⟨a.1.profile s, a.nef.exists.imp fun _ h R g => .power (h g R) (.expo _)⟩

protected theorem size (n : ℤ) : IsNef fun (i : σ) (_ : H) (_ : P) => size n i := by
  simpa [size_intCast, zpow_mul] using ((Nef.ell (𝕜 := ⊥) (P := P) n).isNef (σ := σ) (H := H)).power .N

protected theorem prod {s : Finset α} {ρ : α → σ → H → P → ℝ≥0} (h : ∀ a ∈ s, IsNef (ρ a)) : IsNef fun i g z => ∏ a ∈ s, ρ a i g z := by
  simpa only [Finset.prod_fn] using s.prod_induction ρ IsNef (fun _ _ => .mul) .one h

protected theorem ite [DecidablePred (· ∈ Z)] (m : MeasurableSet Z) (a : IsNef ρ) (b : IsNef τ) :
    IsNef fun i g z => if g ∈ Z then ρ i g z else τ i g z :=
  ⟨a.1.ite m b.1, (a.eventually_seq.and b.eventually_seq).exists.imp fun _ h R g => by split_ifs; exacts [h.1 R g, h.2 R g]⟩

protected theorem comp (h : IsNef ρ) {u : H' → H} (c : Continuous u) (m : Measurable u) {φ : Q → P} (k : IsFn 𝕜 φ) :
    IsNef fun i g z => ρ i (u g) (φ z) :=
  ⟨h.1.comp c m k, let ⟨F, h⟩ := h.seq; ⟨F ⊔ 𝕜, fun S g => let ⟨R, l⟩ := k.exists_mapsTo S; (h R (u g)).comp le_sup_left (k.mono le_sup_right) l⟩⟩

theorem leaf (h : IsNef ρ) (g : H) : IsNef fun i (_ : H') => ρ i g := ⟨h.1.leaf g, h.seq.imp fun _ h R _ => h R g⟩

end IsNef

theorem _root_.SteinbergRankThree.Half.Ample.isWide (h : Ample ω) (p : 0 < ε) : IsWide ω fun (i : σ) (_ : H) z => ω z ^ expo ε i :=
  ⟨by ordinary, ε, p, by simpa [(h.1 _).ne'] using IsNef.one⟩

namespace IsWide

protected theorem congr (h : IsWide ω ρ) (a : Ample ω) (w : IsWeight τ) (e : ∀ R g, ∀ᶠ i in σ.𝒰, EqOn (ρ i g) (τ i g) (region P R)) : IsWide ω τ :=
  ⟨w, h.out.imp fun _ h => ⟨h.1, h.2.congr (by ordinary) fun R g => (e R g).mono fun _ e _ m => congrArg (· / _) (e m)⟩⟩

theorem isNef (h : IsWide ω ρ) (a : Ample ω) : IsNef ρ := by
  obtain ⟨ε, -, h⟩ := h.out
  simpa [(a.1 _).ne'] using h.mul (a.isNef.power (.expo ε))

theorem mul_right (h : IsWide ω ρ) (b : IsNef τ) : IsWide ω fun i g z => ρ i g z * τ i g z :=
  ⟨h.1.mul b.1, h.out.imp fun _ h => ⟨h.1, by simpa only [mul_div_right_comm] using h.2.mul b⟩⟩

theorem mul_left (h : IsWide ω ρ) (b : IsNef τ) : IsWide ω fun i g z => τ i g z * ρ i g z := by simpa only [mul_comm] using h.mul_right b

protected theorem eventually (h : IsWide ω ρ) (a : Ample ω) : ∀ᶠ ε in 𝓝[>] 0, IsWide ω fun i g z => ρ i g z / ω z ^ expo ε i := by
  obtain ⟨w, δ, p, h⟩ := h
  filter_upwards [Ioo_mem_nhdsGT p] with ε ⟨p, l⟩
  refine ⟨by ordinary, δ - ε, sub_pos.2 l, h.congr (by ordinary) fun R g => (eventually_exponent_eq_add_sub p.le l.le).mono fun i e z _ => ?_⟩
  simp only [e, pow_add, div_div]

theorem leaf (h : IsWide ω ρ) (g : H) : IsWide ω fun i (_ : H') => ρ i g := ⟨h.1.leaf g, h.out.imp fun _ h => ⟨h.1, h.2.leaf g⟩⟩

end IsWide

macro_rules | `(tactic| ordinary) => `(tactic| (with_reducible show IsNef _); first
  | (with_reducible assumption)
  | ordinary_by IsNef.one, IsNef.ell, IsNef.inv_ell, IsNef.nnnorm, IsNef.size, IsNef.mul, IsNef.pow, IsNef.power, IsNef.profile, IsNef.prod, IsNef.ite,
      IsNef.sup, Ample.isNef
  | (with_reducible apply IsWide.isNef (by assumption)); ordinary)

macro_rules | `(tactic| ordinary) => `(tactic| (with_reducible show IsWide _ _); first
  | (with_reducible assumption)
  | ordinary_by IsWide.mul_right, IsWide.mul_left
  | (with_reducible refine Ample.isWide ?_ (by positivity)); ordinary)

end SteinbergRankThree.Lam
