import Gln.GaussianModel.SteinbergForms.Theta.ManySolutions.InductionStep
import Gln.GaussianModel.SteinbergForms.Theta.ManySolutions.Blocks
import Gln.GaussianModel.SteinbergForms.Theta.ManySolutions.LeadingDigitReadingMarks
import Gln.GaussianModel.SteinbergForms.Theta.ManySolutions.Primes

noncomputable section
namespace SteinbergForms.Theta.Many
open Abelian hiding Model
open GaussianFoundations Maass Legs Filter Topology Matrix Finset Module
open Legs.Heights (fld)
open scoped Pointwise ComplexOrder Matrix.Norms.Elementwise
open Real (exp)

variable {V ι α β : Type} [AddCommGroup V] [Fintype ι] [Fintype α] [AddCommGroup α] [Fintype β] {τ : Scale} {L : Lin} [World L] {W : AllFields τ L}
  {Λ : Submodule ℤ V} {G H : Matrix ι ι ℂ} {a : α → V} {Y : α → L.Sub Unit} {s b c ε η θ R C : ℝ} {p₀ q : ℕ}

omit [Fintype α] in
theorem Tilts.exists_cells {T γ : Type} [AddCommGroup T] (t : Tilts β Y R c η) (grid : IsGrid q Λ a) (e : (V ⧸ Λ) ≃+ T) {cl : T → γ} {g : β → T} (tor : ∀ i, q • g i = 0)
    (h : ∀ a b, q • (a - b) = 0 → cl a = cl b → ∃ k : β → ℤ, (∀ i, |(k i : ℝ)| ≤ R) ∧ a = b + ∑ i, k i • g i) :
    ∃ X : γ → L.Sub Unit, (∀ g, rk (X g) = c) ∧ ∀ i, exc (X (cl (e (Λ.mkQ (a i))))) (Y i) ≤ η * c := by
  let f : α →+ T := e.toAddMonoidHom.comp (.mk' (fun i => Λ.mkQ (a i)) fun i j => (Submodule.Quotient.eq Λ).2 (grid.add i j))
  have inj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun i z => grid.zero i (by simpa [f] using z)
  choose u eu using fun i => show ∃ u, f u = g i by
    obtain ⟨v, z⟩ := (e.surjective.comp Λ.mkQ_surjective) (g i)
    exact (grid.onto v ((Submodule.Quotient.mk_eq_zero Λ).1 (e.injective (by rw [← Λ.mkQ_apply, map_nsmul, map_nsmul, map_zero, ← tor i, ← z]; rfl)))).imp
      fun _ m => (congrArg e ((Submodule.Quotient.eq Λ).2 m)).trans z
  choose X rank near using fun x => t (Function.invFun (cl ∘ f) x) u
  refine ⟨X, rank, fun i => ?_⟩
  obtain ⟨k, l, z⟩ := h (f i) (f (Function.invFun (cl ∘ f) (cl (f i))))
    (by rw [← map_sub]; exact (map_nsmul e ..).symm.trans (e.map_eq_zero_iff.2 ((map_nsmul Λ.mkQ ..).symm.trans ((Submodule.Quotient.mk_eq_zero Λ).2 (grid.smul _)))))
    (Function.invFun_eq (f := cl ∘ f) ⟨i, rfl⟩).symm
  simp only [← eu, ← map_zsmul, ← map_sum, ← map_add] at z
  exact (congrArg (fun j => exc _ (Y j)) (inj z)).trans_le (near _ k l)

theorem card_weight_le {w : ι → ℝ} (p : ∀ i, 0 < w i) {N : ℝ} (l : ∀ i, w i ≤ N) : Nat.card {d : ι →₀ ℕ // Finsupp.weight w d < 3 * N} ≤ (4 * N) ^ Fintype.card ι / ∏ i, w i := by
  have lt (d : {d : ι →₀ ℕ // Finsupp.weight w d < 3 * N}) (i) : d.1 i < ⌈3 * N / w i⌉₊ := Nat.lt_ceil.2 ((lt_div_iff₀ (p i)).2 (d.2.trans_le' (by
    rw [Finsupp.weight_eq_sum, ← nsmul_eq_mul]; exact single_le_sum (f := fun i => d.1 i • w i) (fun i _ => nsmul_nonneg (p i).le _) (mem_univ i))))
  grw [Nat.card_le_card_of_injective (fun d i => Fin.mk _ (lt d i)) fun _ _ e => by ext i; exact congr(($e i).1)]
  rw [Nat.card_pi, Nat.cast_prod, ← card_univ, ← prod_const, ← prod_div_distrib]
  refine prod_le_prod₀ (by simp) fun i _ => ?_
  have := p i; have := this.trans_le (l i)
  grw [Nat.card_fin, Nat.ceil_lt_add_one (by positivity)]; field_simp; linarith [l i]

variable [Module ℚ V] {A : Torus V ι} {y : Polarised A}

omit [Fintype α] [AddCommGroup α] in
theorem vanishes_iff_leads {x : Problem V ι α} {μ : (ι →₀ ℕ) → _} (h : ∀ d, x.Leads d (μ d)) {ν f} : x.Vanishes ν f ↔ ∀ d, Finsupp.weight x.weight d < ν → μ d f = 0 := by
  choose k z h using h
  refine ⟨fun v d l => by rw [h d f fun j k => v j (k.trans l), Problem.vanishes_iff.1 v d l, mul_zero], fun e => Problem.vanishes_iff.2 fun d l => by_contra fun n => ?_⟩
  obtain ⟨d, ⟨l, n⟩, min⟩ := Set.exists_min_image {d | Finsupp.weight x.weight d < ν ∧ MvPowerSeries.coeff d ((Germ.ofMatrix x.frame).pull f) ≠ 0} (Finsupp.weight x.weight)
    ((Heights.finite_weight x.weight_pos _).subset fun _ h => h.1.le) ⟨d, l, n⟩
  exact mul_ne_zero (z d) n ((h d _ (Problem.vanishes_iff.2 fun j lt => by_contra fun z => (min j ⟨lt.trans l, z⟩).not_gt lt)).symm.trans (e d l))

theorem norm_sum_conj_le {B : Torus V ι} {Λ' σ} {c : A.Conjugate Λ σ B Λ'} (h : A.Ample Λ H) {F : β → _} {f : β → _} (j : ∀ u, IsConj c H (F u) (f u)) (v : ∀ u, ValuesLe (F u) b)
    (x : β → ℂ) (z) : ‖(∑ u, x u • f u) z‖ * weight (c.cls H) z ≤ Fintype.card β * (‖x‖ * b) := by
  have : 0 ≤ weight (c.cls H) z := Real.exp_nonneg _
  grw [Finset.sum_apply, norm_sum_le, sum_mul, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun u _ => by rw [Pi.smul_apply, norm_smul, mul_assoc]; exact mul_le_mul (norm_le_pi_norm x u) ((j u).le h (v u) z) (by positivity) (by simp)

variable [A.Algebraic] [Nonempty ι] [DecidableEq ι] [HasAdic W] [Λ.IsLattice ℚ]

variable (A Λ H ε C) in
def AllCells : Prop := ∀ σ, ∃ (B : Torus V ι) (Λ' : _) (c : A.Conjugate Λ σ B Λ'), HasCells (c.cls H) B Λ' ε C

omit [Nonempty ι] [DecidableEq ι] in
theorem eventually_allCells (h : A.Ample Λ H) (p : 0 < ε) : ∀ᶠ C in atTop, AllCells Λ H ε C A := by
  obtain ⟨s, inst, all⟩ := exists_conjugates A Λ
  filter_upwards [s.eventually_all.2 fun x m => have := inst x m; eventually_all.2 fun h : (x.2.2 H).PosDef => eventually_hasCells x.1 x.2.1 h p] with C k σ
  obtain ⟨B, Λ', c, m⟩ := all σ
  exact ⟨B, Λ', c, k _ m (c.ample h).posDef⟩

variable (W A Λ) in
theorem exists_le_solutions : ∃ C₀ ≥ (0 : ℝ), ∀ {α : Type} [Fintype α] [AddCommGroup α] {y : Polarised A} {H} (amp : A.Ample y.Λ H) {a : α → V} {Y : α → L.Sub Unit} {k m q p₀ h : ℕ} (pk : 0 < k)
    {s b c ε η θ R C : ℝ}, y.Λ = Λ → HasModel (problem y (amp.nsmul pk) a 0) p₀ (q : ℝ)⁻¹ (s⁻¹ * k) R → AllCells Λ H ε C A → IsGrid q Λ a → (∀ i, Neutral (Y i)) →
    Tilts (Fin (2 * Fintype.card ι)) Y (C * q / m) c η → c ∈ Set.Icc 0 1 → 0 < s → 0 < θ → 0 ≤ R → 0 ≤ ε → 0 ≤ η → 0 ≤ b → 0 < m → C * m ≤ q →
    R * 3 + 1 + C₀ * ‖H‖ * (s / q ^ 2) < h → R * 3 + 1 + C * (s / q ^ 2) + θ + 4 < s / (C * m ^ 2) →
    Fintype.card α * 4 ^ Fintype.card ι ≤ b * (A.vol Λ (s • H) * ∏ i, y.weight i) →
      c - ε - b * (η * c) - 3 * h / θ ≤ (problem y (amp.nsmul pk) a 0).polarised.solutions W (s / k) 3 a Y := by
  refine (exists_heightLe A Λ).imp fun C₀ => .imp_right ?_
  rintro sup α _ _ y H amp a Y k m q p₀ h pk s b c ε η θ R C rfl ⟨g, K, D, pD, gen, val, model⟩ cells grid neutral tilts hc ps pθ pR pε pη pb pm le height depth few
  have pos : 0 < s / k := by positivity
  have lim := Problem.tendsto_ceil (τ := τ) pos
  obtain ⟨n, en⟩ : ∃ n : τ → ℕ, ∀ i, ⌈s / k * τ.N i⌉₊ = n i := ⟨_, fun _ => rfl⟩
  have pn (i) : 0 < n i := en i ▸ Nat.ceil_pos.2 (mul_pos pos (mod_cast τ.N_pos i))
  simp only [en] at lim
  obtain ⟨B, mem, -, dim⟩ := gen.exists_basis pos lim (by classical exact 1)
  obtain ⟨ch, full⟩ := Problem.exists_full W B pos
  have poly : τ.Poly fun i => Fintype.card (Fin (B.dim i)) := ((Scale.Poly.const (⌊(s / k) ^ Fintype.card ι * A.vol y.Λ (k • H)⌋₊.succ)).mul (Scale.Poly.N.pow (Fintype.card ι))).mono <|
    (B.tendsto_dim.eventually_le_const (Nat.lt_succ_floor _)).mono fun i h => by
      rw [div_le_iff₀ (pow_pos (mod_cast τ.N_pos i) _)] at h; rw [Fintype.card_fin]; exact_mod_cast h
  replace sup (i u) := sup rfl rfl gen val _ (pn i) _ (mem i u)
  choose μ lead _ rat φ eφ bound using fun i => model (n i) (pn i)
  have rate {y z} (l : R * 3 + y * (s / k) < z) : ∀ᶠ i in τ.𝒰, D * exp (R * (3 * τ.N i)) * exp (y * n i) ≤ exp (z * τ.N i) := by
    filter_upwards [(((tendsto_const_nhds (x := Real.log D).div_atTop τ.tendsto_cast).add_const (R * 3)).add (lim.const_mul y)).eventually_le_const (u := z) (by simpa)] with i l
    have := τ.N_pos i
    grw [← Real.exp_log pD, ← Real.exp_add, ← Real.exp_add, ← l]; exact (congrArg _ (by field)).le
  let κ (i) := {d : ι →₀ ℕ // Finsupp.weight y.weight d < 3 * τ.N i}
  have this (i) : Fintype (κ i) := ((Heights.finite_weight y.weight_pos (3 * τ.N i)).subset (t := {d | Finsupp.weight y.weight d < 3 * τ.N i}) fun _ h => h.out.le).fintype
  have this (i) : Nonempty (κ i) := ⟨0, by simpa using τ.N_pos i⟩
  let M (j i) : Matrix (κ i) (Fin (B.dim i)) (fld K) := .of fun d u => ⟨_, (rat i j d _ (mem i u)).1⟩
  have ker (j i) : LinearMap.ker ((M j i).map (fld K).subtype).mulVecLin = B.ker (a j, 3) i := by
    ext z; rw [Problem.mem_ker, vanishes_iff_leads (lead i j)]; simp [funext_iff, mulVec, dotProduct, M, κ, mul_comm]
  refine (le_count_of_cells (fld K).subtype full (A := M) (fun j => ?_) neutral pθ pε (mul_nonneg pη hc.1) pb hc poly ?_ fun e => ?_).trans_eq
    (by simp only [ofMatrices, ker]; exact B.equiv _ pos full (fun j => (a j, 3)) Y)
  · filter_upwards [rate (y := s⁻¹ * k + C₀ * ‖k • H‖ * (q : ℝ)⁻¹ ^ 2) (height.trans_eq' (by rw [RCLike.norm_nsmul ℝ, nsmul_eq_mul]; field))] with i l d u
    refine ⟨(isIntegral_algHom_iff (fld K).subtype.toIntAlgHom Subtype.val_injective).1 (rat i j d _ (mem i u)).2, house_le_iff.2 ((NumberField.InfinitePlace.le_iff_le ..).2 fun e => ?_)⟩
    obtain ⟨e, rfl⟩ := exists_extension (fld K).subtype e
    refine (congrArg norm (eφ i j d e _)).ge.trans ((bound _ _ _ _ _ _ ((sup i u).2.2 _ e _)).trans (le_trans ?_ l))
    gcongr; exact d.2.le
  · filter_upwards [dim, eventually_all.2 fun j => τ.tendsto_cast.eventually_ge_atTop (y.weight j)] with i dim big
    have v := Torus.vol_pos (A := A) (Λ := y.Λ) amp.posDef
    have := pn i; have := prod_pos (s := univ) fun j _ => y.weight_pos j
    rw [Fintype.card_fin, ← Nat.cast_pos (α := ℝ), dim, Problem.dim, Torus.vol_nsmul]
    refine ⟨by positivity, ?_⟩
    grw [← Nat.card_eq_fintype_card (α := κ i), card_weight_le y.weight_pos big, ← en, ← Nat.le_ceil, mul_pow 4, mul_div_assoc, ← mul_assoc, few, Torus.vol_smul, mul_pow, div_pow]
    exact le_of_eq (by field)
  obtain ⟨e, rfl⟩ := exists_extension (fld K).subtype e
  obtain ⟨σ, rfl⟩ := Heights.exists_toC_comp_eq e
  obtain ⟨A', Λ', cj, cells⟩ := cells σ
  obtain ⟨γ, _, cl, gs, tor, prog, cells⟩ := cells m q pm le
  obtain ⟨X, rank, near⟩ := tilts.exists_cells grid cj.addr tor prog
  refine ⟨γ, ‹_›, _, X, rank, near, ?_⟩
  filter_upwards [((Ordinary.tendsto_degree pos lim).atTop_mul_const' pk).eventually cells, dim, poly.le_exp one_pos,
    rate (y := s⁻¹ * k + (C * k / q ^ 2 - k / (C * m ^ 2))) (z := -θ - 4) (by
      rw [show (s⁻¹ * k + (C * k / q ^ 2 - k / (C * m ^ 2))) * (s / k) = 1 + C * (s / q ^ 2) - s / (C * m ^ 2) by
        simp only [div_eq_mul_inv _ (C * _)]; generalize (C * m ^ 2)⁻¹ = u; field]
      linarith)] with i ⟨t, x, sum, small⟩ dim size l
  have amp' := (amp.nsmul pk).nsmul (pn i)
  rw [mul_smul, ← map_nsmul, ← map_nsmul] at sum small
  choose f conj using fun u => exists_isConj cj amp' (sup i u).1
  have th (z : _ → ℂ) : ∑ u, z u • f u ∈ _ := Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (conj u).mem
  refine ⟨fun g => #(t g), by rwa [cj.vol_eq amp', Torus.vol_nsmul, ← Problem.dim.eq_1 (problem y (amp.nsmul pk) a 0), ← dim, ← Fintype.card_fin (B.dim i)] at sum, fun g => ?_⟩
  let Ψ : Matrix (t g) _ ℂ := .of fun d u => MvPowerSeries.coeff d (taylor (shift (cj.cls (n i • k • H)) (x g) (f u)))
  refine ⟨LinearMap.ker Ψ.mulVecLin, ?_, ?_⟩
  · beta_reduce; grw [← Fintype.card_coe, ← Ψ.rank_le_card_height, add_comm, Matrix.rank, LinearMap.finrank_range_add_finrank_ker, finrank_fintype_fun_eq_card]
  rintro j rfl z zero d
  replace small := small _ (th z) _ (norm_sum_conj_le amp' conj (fun u => (sup i u).2.1) z)
  obtain ⟨v, r⟩ := Λ'.mkQ_surjective (cj.addr (y.Λ.mkQ (a j)))
  replace small := small v fun d m => by
    rw [r] at m ⊢
    simp only [map_sum, map_smul]
    rw [(HasTaylor.sum univ fun u => (hasTaylor_taylor (differentiable_shift (conj u).mem.1 _ _)).smul (z u)).taylor_eq]
    simp only [map_sum, map_smul]
    exact (dotProduct_comm z (Ψ ⟨d, m⟩)).trans (congrFun zero ⟨d, m⟩)
  have main := bound i j d (toC.comp σ) _ _ ⟨_, HasTaylor.sum univ fun u => ((conj u).jet r.symm).smul (z u), fun w l => le_of_eq_of_le (by
    simp only [smul_comm (z _), ← smul_sum, map_sum, map_smul]; rw [Pi.smul_apply, norm_smul, norm_inv, norm_const, inv_one, one_mul]) (small w l)⟩
  simp only [map_sum, map_smul, eφ] at main
  refine (congrArg norm (sum_congr rfl fun u _ => mul_comm _ _)).trans_le (main.trans ?_)
  grw [size, show Finsupp.weight y.weight d.1 ≤ _ from d.2.le, show (-θ - 3) * τ.N i = 1 * τ.N i + (-θ - 4) * τ.N i by ring, Real.exp_add, ← l, add_mul, Real.exp_add]
  push_cast; ring_nf; rfl

variable (W A Λ G ε C) in
def Starts (B : ℝ) : Prop := ∀ {α : Type} [Fintype α] [AddCommGroup α] {y : Polarised A} {a : α → V} {Y : α → L.Sub Unit} {q : ℕ} {S l r t c η R : ℝ},
  y.Λ = Λ → y.pol = t • G → Bounds y S l r → t ≤ B / l → (B * (r * l))⁻¹ ≤ t → B⁻¹ ≤ y.size → IsGrid q Λ a → Fintype.card α ≤ (q ^ 2) ^ Fintype.card ι → (∀ i, Neutral (Y i)) →
    Tilts (Fin (2 * Fintype.card ι)) Y R c η → c ∈ Set.Icc 0 1 → 0 ≤ η → C * (cost q S r * r) ≤ R → R ≤ q →
      c - 3 * ε - 2 * 4 ^ Fintype.card ι * B * (η * c) ≤ y.solutions W (q ^ 2) 3 a Y

variable (W A Λ) in
theorem eventually_starts (p : G.PosDef) (real : G ∈ Submodule.span ℝ {H | A.Rational H}) (pε : 0 < ε) {B} (pB : 0 < B) :
    ∀ᶠ x in 𝓝 G ×ˢ atTop, x.1.IsHermitian → Starts W Λ x.1 ε x.2 A B := by
  have cont : Continuous (A.vol Λ) := by unfold Torus.vol; fun_prop
  obtain ⟨H, amp, s, ps, above, ⟨near, -⟩, half⟩ := exists_above Λ p real ((eventually_vol (A := A) Λ p pε).and
    (((cont.tendsto G).const_mul 2).eventually_const_lt (lt_two_mul_self (Torus.vol_pos p))))
  obtain ⟨C₀, p₀, main⟩ := exists_le_solutions W Λ A
  obtain ⟨C₁, o₁, model⟩ := exists_hasModel' A Λ
  obtain ⟨C, o, cells⟩ := ((eventually_ge_atTop 1).and (eventually_allCells amp pε)).exists
  obtain ⟨E, eE⟩ : ∃ E, E = 3 * C₁ + 6 + (C₀ * ‖H‖ + C) * (s * B) := ⟨_, rfl⟩
  have oE : 1 ≤ E := eE ▸ le_add_of_le_of_nonneg (by linarith) (by positivity)
  filter_upwards [(((tendsto_id.const_sub (s • H)).eventually (eventually_posDef above)).and <| ((((cont.tendsto G).div_const _).const_sub 1).eventually_lt_const near).and <|
    (cont.tendsto G).eventually_lt_const half).prod_mk ((eventually_ge_atTop (2 * C * C)).and (eventually_ge_atTop (4 * C ^ 3 * B / s * (E * (1 + 6 / ε)))))]
  rintro ⟨G, C'⟩ ⟨⟨above, near, half⟩, big, big'⟩ her α _ _ y a Y q S l r t c η R rfl pol b up low size grid card neutral tilts hc pη long short
  dsimp only at *
  have pl := b.pos; have or := b.one_le; have oc := b.cost_one_le_constant q
  have pt : 0 < t := low.trans_lt' (by positivity)
  have pC : 0 < C' := big.trans_lt' (by positivity)
  have wide : 2 * C * C ≤ R := by grw [← long, ← oc, ← or, big]; simp
  have oR : 1 ≤ R := by nlinarith
  have pq : 0 < q := Nat.one_le_cast.1 (oR.trans short)
  obtain ⟨p₀, model, l₀⟩ := (model.and (eventually_ge_atTop q)).exists
  obtain ⟨k, pk, model⟩ := model amp (s := q ^ 2 * t * s) rfl pq (fun _ _ d => (Nat.le_of_dvd pq d).trans l₀) grid.smul b (by positivity)
  have inv : 1 / l ≤ cost q S r / l := by grw [oc]
  have one := (one_le_one_div pl b.le_one).trans inv
  obtain ⟨h, eh⟩ : ∃ h, cost q S r / l = h := ⟨_, rfl⟩
  rw [eh] at inv one model
  grw [div_eq_mul_one_div, inv] at up
  have om : 1 ≤ C * q / R := by rw [one_le_div (by positivity)]; nlinarith
  obtain ⟨m, m₁, m₂⟩ : ∃ m : ℕ, C * q / R ≤ m ∧ m ≤ 2 * (C * q / R) := ⟨_, Nat.le_ceil _, Nat.ceil_le_two_mul (by linarith)⟩
  have pm : 0 < m := Nat.one_le_cast.1 (om.trans m₁)
  have cancel : q ^ 2 * t * s / q ^ 2 = t * s := by field
  have z₁ : 0 ≤ C₀ * ‖H‖ * (s * B) * h := by positivity
  have z₂ : 0 ≤ C * (s * B) * h := by positivity
  have pw := prod_pos (s := univ) fun j _ => y.weight_pos j
  have key := main amp pk (m := m) (h := ⌈E * h⌉₊) (θ := 6 / ε * (E * h)) (b := 2 * 4 ^ Fintype.card ι * B) rfl (model 0) cells grid neutral
    (fun a u => (tilts a u).imp fun _ => .imp_right fun h k l => h k fun i => (l i).trans ((div_le_comm₀ (by positivity) (by positivity)).1 m₁)) hc
    (by positivity) (by positivity) (by positivity) pε.le pη (by positivity) pm (by grw [m₂, ← wide]; exact le_of_eq (by field))
    (by grw [cancel, up, ← Nat.le_ceil, eE]; linarith) (by
      calc _ < E * h * (1 + 6 / ε) := by grw [cancel, up, mul_one_add]; nth_rw 2 [eE]; linarith
        _ = 4 * C ^ 3 * B / s * (E * (1 + 6 / ε)) * (cost q S r * r) * 1 * (B * (r * l))⁻¹ * s / (4 * C ^ 3) := by rw [← eh]; field
        _ ≤ R * R * t * s / (4 * C ^ 3) := by grw [big', long, low]; gcongr
        _ ≤ _ := by grw [m₂]; exact le_of_eq (by field)) (by
      rw [Polarised.size, pol, Torus.vol_smul, inv_le_iff_one_le_mul₀ pB] at size
      grw [half] at size
      grw [card, mul_smul, Torus.vol_smul, mul_pow]
      exact (le_mul_of_one_le_right (by positivity) size.le).trans_eq (by push_cast; ring))
  have eq : (q ^ 2 * t * s / k) • k • H = (q ^ 2 * t) • s • H := by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, div_mul_cancel₀ _ (by positivity)]
  have back := abs_solutions_le (W := W) (ν := 3) (a := a) (Y := Y) (y := y) (z := (problem y (amp.nsmul pk) a 0).polarised) (w := q ^ 2) (s := q ^ 2 * t * s / k)
    (by positivity) (by positivity) rfl rfl
  rw [Problem.polarised_pol, eq, pol, ← mul_smul _ t, ← smul_sub, Torus.vol_smul, Torus.vol_smul (_ * t), mul_div_mul_left _ _ (by positivity)] at back
  grw [Nat.ceil_le_two_mul (by nlinarith), show 3 * (2 * (E * h)) / (6 / ε * (E * h)) = ε by field] at key
  linarith [(abs_le.1 (back ((above ((amp.posDef.smul ps).1.sub her)).smul (by positivity)).posSemidef)).1]

end SteinbergForms.Theta.Many
