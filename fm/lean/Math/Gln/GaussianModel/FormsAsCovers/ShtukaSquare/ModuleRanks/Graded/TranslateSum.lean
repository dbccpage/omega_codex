import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.ApproximateGeneratorsCertificate

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Layer
open GaussianFoundations.Laurent QuaternionForms Submodule
open scoped ENNReal
variable {R 𝔾 Ω I I' I'' ι κ : Type} [Sections R] [Group 𝔾] [MulSemiringAction 𝔾 R] {w : ℚ} {𝓦 : Set ℚ} {𝓣 : Finset ℚ}

section
variable [Fintype I] [Fintype I'] [Fintype I''] {X X' X'' : I → ι → R}

open Classical in
def Covers (X X' : I → ι → R) : Prop := ∃ α β : Matrix I I (consts R), α * β = 1 ∧ ∀ i j k, (α i j).1 * X j k = X' i k * (α i j).1

theorem covers_iff [DecidableEq I] : Covers X X' ↔ ∃ α β : Matrix I I (consts R), α * β = 1 ∧ ∀ i j k, (α i j).1 * X j k = X' i k * (α i j).1 := by
  unfold Covers; congr!

theorem Covers.trans : Covers X X' → Covers X' X'' → Covers X X'' := fun ⟨a, b, e, h⟩ ⟨a', b', e', h'⟩ => ⟨a' * a, b * b', by
  classical rw [mul_assoc, ← mul_assoc a, e, one_mul, e'], fun i j k => by
  simp only [Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [mul_assoc, h, ← mul_assoc, h', mul_assoc]⟩

theorem Covers.pi {X X' : I' → I → ι → R} (h : ∀ a, Covers (X a) (X' a)) : Covers (fun x : I × I' => X x.2 x.1) fun x => X' x.2 x.1 := by
  classical
  choose α β e h using fun a => covers_iff.1 (h a)
  refine covers_iff.2 ⟨.blockDiagonal α, .blockDiagonal β, by simp only [← Matrix.blockDiagonal_mul, e]; exact Matrix.blockDiagonal_one, fun i j k => ?_⟩
  rw [Matrix.blockDiagonal_apply]; split_ifs with e; exacts [e ▸ h .., by simp]

theorem Covers.equiv (h : Covers X X') (e : I' ≃ I) : Covers (X <| e ·) (X' <| e ·) := by
  classical
  obtain ⟨α, β, k, h⟩ := covers_iff.1 h
  exact covers_iff.2 ⟨α.submatrix e e, β.submatrix e e, by simp [k], fun _ _ => h _ _⟩

theorem _root_.FormsAsCovers.Blur.Mixture.covers {p q : ι → R} (h : Mixture 𝔾 p q) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (γ : I → 𝔾), Covers (fun _ => q) (γ · • p) := by
  induction h with
  | base g => exact ⟨Unit, inferInstance, inferInstance, fun _ => g, covers_iff.2 ⟨1, 1, by simp, by simp⟩⟩
  | @mix E q q' _ _ u a b x y =>
    obtain ⟨I, _, _, γ, x⟩ := x; obtain ⟨I', _, _, γ', y⟩ := y
    let α : Matrix (Fin 2) (Fin 2) (consts R) := .of fun i j => ⟨E j i, u.const ..⟩
    have swap : Covers (fun _ i => E 0 0 * q i + E 1 1 * q' i) ![q, q'] := by
      refine covers_iff.2 ⟨α, α, ?_, fun i j k => ?_⟩
      · have := u.sum; ext i j; fin_cases i <;> fin_cases j <;> simp_all [Matrix.mul_apply, α, u.mul]
      · fin_cases i <;> simp [α, mul_add, ← mul_assoc, u.mul, a _ _ _, b _ _ _]
    have two (a : Fin 2) : Covers (fun _ : I × I' => ![q, q'] a) fun z => ![γ z.1, γ' z.2] a • p := by
      fin_cases a
      exacts [Covers.pi fun _ : I' => x, (Covers.pi fun _ : I => y).equiv (.prodComm ..)]
    exact ⟨(I × I') × Fin 2, inferInstance, inferInstance, _, ((Covers.pi fun _ : I × I' => swap).equiv (.prodComm ..)).trans (.pi two)⟩

theorem Covers.cert {Y : Space R} {v : ι → ℚ} {P Q : Set ι} {r ε} (h : Covers X X') :
    let F (X : I → ι → R) (P : Set ι) (i : I) := (fun k => (v k, X i k)) '' P
    Cert Y (F X P) (F X Q) (F X P) 𝓦 𝓣 r ε → Cert Y (F X' P) (F X' Q) (F X' P) 𝓦 𝓣 r ε := by
  classical
  intro F c
  obtain ⟨α, β, e, h⟩ := covers_iff.1 h
  have maps (P i j) : ∀ p ∈ F X P j, (α i j).1 * p.2 ∈ rspan (F X' P i) p.1 := by
    rintro _ ⟨k, m, rfl⟩; rw [h]; exact const_mem_rspan ⟨k, m, rfl⟩ (α i j).2
  refine (c.map (η := 0) (fun i j => (α i j).1) (maps Q) (maps P) fun T _ => (Y.G.eq_zero (le_sup_of_le_left (directSumIdeal_le ?_))).le).mono le_rfl le_rfl (by simp)
  rintro i _ ⟨k, m, rfl⟩ ξ x
  refine ⟨fun j => X j k • (β j i).1 • ξ, fun j _ => smul_mem_generatedSubmodule (p := (v k, _)) ⟨k, m, rfl⟩ (Y.const_smul_mem (β j i).2 x), funext fun l => ?_⟩
  have := congrArg Subtype.val (congrFun₂ e l i)
  simp only [Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul] at this
  simp only [mat_apply, ← mul_smul, ← mul_assoc, h]
  simp only [mul_assoc, ← Finset.sum_smul, ← Finset.mul_sum, this]
  obtain rfl | n := eq_or_ne l i; exacts [by simp, by simp [n]]

end

variable {Y : Geometry R} {C t r ε : ℝ} (sym : Y.Symmetric 𝔾) (strong : Y.Strong 𝔾) (hom : Y.Uniform 𝔾 C) (pos : 0 < t) (le : ∀ T ∈ 𝓣, C * t ≤ T - w)
include sym strong hom pos le

theorem exists_certificate_row [Fintype κ] {p : Option κ → R} {v : Option κ → ℚ} (mem : ∀ i, p i ∈ sec R (v i)) (deg : v none = w) (hi : r ≤ 1)
    (count : Y.G (Y.im (p none) t) (Y.rels p (v ·) t) < .ofReal (r * Y.len (Y.Γ t))) (pε : 0 < ε) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (γ : I → 𝔾), let F (P : Set (Option κ)) (i : I) := (fun k => (v k, γ i • p k)) '' P
      Cert Y.toSpace (F {none}) (F (.range some)) (F {none}) {w} 𝓣 (Fintype.card I * .ofReal r) (Fintype.card I * .ofReal ε) := by
  classical
  replace count := ENNReal.toReal_lt_of_lt_ofReal count
  have pr := pos_of_mul_pos_left (ENNReal.toReal_nonneg.trans_lt count) (Y.len_nonneg _)
  obtain ⟨k, pk, count⟩ := ((Filter.eventually_gt_atTop 0).and ((((tendsto_nat_floor_mul_div_atTop pr.le).comp tendsto_natCast_atTop_atTop).mul_const _).eventually_const_lt count)).exists
  have : NeZero k := ⟨pk.ne'⟩
  have few : (⌊r * k⌋₊ : ℝ) ≤ r * k := Nat.floor_le (by positivity)
  dsimp at count; generalize ⌊r * k⌋₊ = n at few count
  obtain ⟨S, -, card⟩ := Finset.exists_subset_card_eq (s := (.univ : Finset (Fin k))) (n := n) (by simpa using few.trans (mul_le_of_le_one_left (by positivity) hi))
  obtain ⟨E, u, const, -⟩ := exists_passing (R := R) (Fin k) Set.countable_empty
  have idem (S : Finset (Fin k)) : (∑ i ∈ S, E i i) * ∑ i ∈ S, E i i = ∑ i ∈ S, E i i := by simp +contextual [Finset.sum_mul_sum, u.mul]
  have norm : n / k ≤ ‖∑ i ∈ S, E i i‖ := by
    have := (congrArg norm ((S.sum_add_sum_compl _).trans u.sum)).ge.trans ((norm_add_le ..).trans (add_le_add le_rfl (norm_sum_le ..)))
    have l : n ≤ k := by simpa [card] using S.card_le_univ
    have rank (i) : ‖E i i‖ = (k : ℝ)⁻¹ := eq_inv_of_mul_eq_one_right (by simpa using u.norm_corner (x := 1) (by simp) i)
    simp [rank, Finset.card_compl, card, l, sub_mul, pk.ne'] at this
    rw [div_eq_mul_inv]; linarith
  obtain ⟨q, mix, c, mc, small⟩ := exists_mixture sym strong hom mem (sum_mem fun i _ => const i i) (idem S) pos (S := 𝓣.image fun T : ℚ => (T : ℝ) - w)
    (by simpa using le) (count.trans_le ((mul_le_mul_of_nonneg_right norm (Y.len_nonneg _)).trans (Y.len_const (sum_mem fun i _ => const i i) t).ge)) pε
  let F (P : Set (Option κ)) (_ : Fin k) := (fun k => (v k, q k)) '' P
  have base : Cert Y.toSpace (F {none}) (F (.range some)) (F {none}) {w} 𝓣 (k * .ofReal r) (k * .ofReal ε) := by
    refine ⟨w, rfl, S, inferInstance, fun j a => q none * (c * E j a), ?_, fun j a => const_mem_rspan ⟨_, rfl, by simp [deg]⟩ (mul_mem mc (const ..)), fun T m => ?_⟩
    · simpa [card, ENNReal.ofReal_mul pr.le, mul_comm] using ENNReal.ofReal_le_ofReal few
    refine le_trans (Y.G.anti_right (Y' := .pi .univ fun _ => Y.reach q (v ·) (c * ∑ i ∈ S, E i i) (T - w)) ?_) <| (Y.G.pi ..).trans_le <|
      (Finset.sum_le_card_nsmul _ _ _ fun _ _ => le_trans (by simp [F, idealInDegree, deg]) (small _ (Finset.mem_image_of_mem _ m))).trans (by simp)
    rw [← iSup_map_single]
    refine iSup_le fun a => map_le_iff_le_comap.2 (sup_le (iSup_le fun l => Y.times_le.2 fun ξ m => mem_sup_right fun b _ => ?_) (Y.times_le.2 fun ξ m => mem_sup_left ?_))
    · obtain rfl | n := eq_or_ne b a
      · simpa using smul_mem_generatedSubmodule (𝔞 := F (.range some) b) (p := (v l, q l)) (T := T) ⟨_, ⟨l, rfl⟩, rfl⟩ (by simpa [deg] using m)
      · simp [n]
    · convert sum_mem (t := .univ) fun (j : S) _ => mem_cols (u := fun (j : S) a => q none * (c * E j a)) j (Y.const_smul_mem (const a j) m) using 1
      ext b
      simp only [Finset.sum_apply, ← mul_smul, mul_assoc, u.mul, ← Finset.sum_smul, ← Finset.mul_sum]
      by_cases e : b = a <;> simp [e, Finset.sum_attach S fun i => E i i]
  obtain ⟨I, _, _, γ, cover⟩ := mix.covers
  exact ⟨Fin k × I, inferInstance, inferInstance, (γ ·.2), ((Covers.pi fun _ : Fin k => cover).equiv (.prodComm ..)).cert
    ((base.copies I).mono le_rfl (le_of_eq (by simp; ring)) (le_of_eq (by simp; ring)))⟩

set_option maxHeartbeats 1600000 in
theorem exists_certificate_kleiman [Fintype Ω] {A B : Ω → Set (ℚ × R)} {T₀ : ℚ} (e₀ : T₀ - w = t) (fa : ∀ ω, (A ω).Finite) (fb : ∀ ω, (B ω).Finite)
    (ma : ∀ ω, ∀ p ∈ A ω, p.1 = w ∧ p.2 ∈ sec R w) (mb : ∀ ω, ∀ p ∈ B ω, p.2 ∈ sec R p.1)
    (count : ∑ ω, Y.G (idealInDegree Y.toSpace (A ω) T₀) (idealInDegree Y.toSpace (B ω) T₀) < .ofReal (r * Y.len (Y.Γ t))) (pε : 0 < ε) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (γ : I → 𝔾), let F (A : Ω → Set (ℚ × R)) (x : I × Ω) := moved (γ x.1 • ·) (A x.2)
      Cert Y.toSpace (F A) (F B) (F A) {w} 𝓣 (Fintype.card I * .ofReal r) (Fintype.card I * .ofReal ε) := by
  classical
  have := fun ω => (fa ω).fintype; have := fun ω => (fb ω).fintype
  obtain ⟨I, _, α, β, o, big⟩ : ∃ (I : Type) (_ : Fintype I) (_ : Ω ↪ I) (_ : (Σ ω, A ω) ↪ I) (_ : I), r ≤ Fintype.card I :=
    ⟨Ω ⊕ (Σ ω, A ω) ⊕ Fin (⌈r⌉₊ + 1), instFintypeSum .., .inl, .trans .inl .inr, .inr (.inr 0), (Nat.le_ceil r).trans (Nat.cast_le.2 (by simp only [Fintype.card_sum, Fintype.card_fin]; omega))⟩
  have : Nonempty I := ⟨o⟩
  have pI : (0 : ℝ) < Fintype.card I := by positivity
  let m (k : Σ ω, A ω) : Ω → R := Pi.single k.1 k.2.1.2
  let f (k : Σ ω, B ω) : Ω → R := Pi.single k.1 k.2.1.2
  obtain ⟨E, u, const, comm⟩ := exists_passing I (Set.toFinite (Set.range m.uncurry ∪ .range f.uncurry)).countable
  have cm (k ω i j) : Commute (m k ω) (E i j) := comm _ (.inl ⟨(k, ω), rfl⟩) i j
  have cf (k ω i j) : Commute (f k ω) (E i j) := comm _ (.inr ⟨(k, ω), rfl⟩) i j
  have pk (j ω s) : packed E α j (Pi.single ω s) = E (α ω) j * s := by simp [packed, Pi.single_apply]
  let p (i : Option (Σ ω, B ω)) : R := i.elim (∑ k, packed E α (β k) (m k)) fun k => packed E α o (f k)
  let v (i : Option (Σ ω, B ω)) : ℚ := i.elim w (·.2.1.1)
  have single (A : Ω → Set (ℚ × R)) : directSumIdeal Y.toSpace A T₀ = ⨆ k : Σ ω, A ω, (Y.Γ (T₀ - k.2.1.1)).map (column _ _ (Pi.single k.1 k.2.1.2)) := by
    simp only [directSumIdeal, idealInDegree, ← iSup_map_single, iSup_sigma, Submodule.map_iSup, iSup_subtype', Space.im, Space.times, ← Submodule.map_comp]
    congr! 5 with ω; ext ξ ω'; by_cases e : ω' = ω <;> simp [e]
  have x (t) : Y.Stable E (Y.Γ t) := fun i j _ => Y.const_smul_mem (const i j)
  rw [← Y.G.pi, ← directSumIdeal, ← directSumIdeal, single, single] at count
  simp only [fun k : Σ ω, A ω => (ma _ _ k.2.2).1, e₀] at count
  rw [Y.len_pack α o u (.iSup fun k => (x _).column (cm k)) (.iSup fun k => (x _).column (cf k))] at count
  obtain ⟨J, _, _, γ, h⟩ := exists_certificate_row sym strong hom pos le (p := p) (v := v) (r := r / Fintype.card I)
    (Option.rec (sum_mem fun k _ => pk .. ▸ const_mul_mem (const ..) (ma _ _ k.2.2).2) fun k => Set.mem_of_eq_of_mem (pk ..) (const_mul_mem (const ..) (mb _ _ k.2.2))) rfl
    ((div_le_one pI).2 big) (by
      rw [div_mul_eq_mul_div, ENNReal.ofReal_div_of_pos pI, ENNReal.ofReal_natCast, ENNReal.lt_div_iff_mul_lt (by simp) (by simp), mul_comm]
      simpa only [Space.rels, p, v, Space.im, Option.elim_none, Option.elim_some, Y.times_sum_packed α o u β (x _) cm, Y.times_packed α o u (x _) (cf _), Submodule.map_iSup,
        show (w : ℝ) + t = T₀ by linarith] using count) (div_pos pε pI)
  have scale (r : ℝ) : (Fintype.card I : ℝ≥0∞) * (Fintype.card J * .ofReal (r / Fintype.card I)) = Fintype.card J * .ofReal r := by
    rw [mul_left_comm, ← ENNReal.ofReal_natCast (Fintype.card I), ← ENNReal.ofReal_mul pI.le, mul_div_cancel₀ _ pI.ne']
  have move (g : 𝔾) {s i j} (h : Commute s (E i j)) : g • (E i j * s) = g • s * E i j := by rw [← h.eq, smul_mul', sym.const g (const ..)]
  have gen (g : 𝔾) (a ω) : E a (α ω) * g • p none = ∑ k : A ω, g • k.1.2 * E a (β ⟨ω, k⟩) := by
    rw [← sym.const g (const a (α ω)), ← smul_mul']
    simp only [p, m, Option.elim_none, pk, Finset.mul_sum, ← mul_assoc, u.mul, Fintype.sum_sigma]
    rw [Finset.sum_eq_single ω (fun b _ n => by simp [n.symm]) (by simp)]
    simpa [Finset.smul_sum] using Finset.sum_congr rfl fun (k : A ω) _ => move g (by simpa [m] using cm ⟨ω, k⟩ ω a _)
  refine ⟨J, ‹_›, ‹_›, γ, ((h.copies I).map (η := 0) (fun (x : J × Ω) y => if y.1 = x.1 then E y.2 (α x.2) else 0) ?_ ?_ fun T _ =>
    (Y.G.eq_zero (le_sup_of_le_left (directSumIdeal_le ?_))).le).mono le_rfl (scale r).le (by rw [zero_add, scale])⟩
  · rintro ⟨j, ω⟩ ⟨j', a⟩ _ ⟨_, ⟨k, rfl⟩, rfl⟩
    dsimp only; split_ifs with e; swap; simp
    rw [e, ← sym.const (γ j) (const a (α ω)), ← smul_mul']
    simp only [p, f, Option.elim_some, pk, ← mul_assoc, u.mul, α.apply_eq_iff_eq]
    split_ifs with e; swap; simp
    rw [move _ (by simpa [f] using cf k k.1 a o)]
    exact const_mem_rspan ⟨k.2, e ▸ k.2.2, rfl⟩ (const ..)
  · rintro ⟨j, ω⟩ ⟨j', a⟩ _ ⟨_, rfl, rfl⟩
    dsimp only; split_ifs with e; swap; simp
    rw [gen, e]
    exact sum_mem fun k _ => const_mem_rspan ⟨k, k.2, Prod.ext (ma _ _ k.2).1 rfl⟩ (const ..)
  · rintro ⟨j, ω⟩ _ ⟨k, mk, rfl⟩ ξ mξ
    refine ⟨fun y => (γ y.1 • p none) • if y.1 = j then E (β ⟨ω, k, mk⟩) y.2 • ξ else 0, fun y _ => smul_mem_generatedSubmodule (p := (w, _)) ⟨_, rfl, rfl⟩ ?_, funext fun ⟨j', ω'⟩ => ?_⟩
    · split_ifs; exacts [Y.const_smul_mem (const ..) (by simpa [(ma _ _ mk).1] using mξ), zero_mem _]
    rw [mat_apply, Fintype.sum_prod_type, Finset.sum_eq_single j' (by simp +contextual) (by simp)]
    obtain n | rfl := ne_or_eq j' j; simp [n]
    simp only [↓reduceIte, ← mul_smul, ← mul_assoc, gen]
    simp only [Finset.sum_mul, mul_assoc, u.mul, β.apply_eq_iff_eq, ← Finset.sum_smul]
    obtain n | rfl := ne_or_eq ω' ω; simp [n]
    simp [← Finset.mul_sum, u.sum]

end FormsAsCovers.Blur.ModuleRanks.Layer
