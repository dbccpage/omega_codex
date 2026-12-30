import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LeadingTerm.TwistedLatticeDimensions
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LeadingTerm.MatrixRank

noncomputable section
namespace SteinbergRankThree.Isogeny.Leading
open GaussianFoundations Maass RankTwoForms Half Lam Bundles MeasureTheory Submodule Filter Topology
open scoped NNReal ENNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {B J P Γ H G : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H]
  [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsLamination P Γ H] [AddCommMonoid G] {L : Label K P Γ H} [Tate] {D : TwistData₂ K B J} {y : B → Character P Γ}
  {T : G → Submodule (UnitBallSubring₆ K) L.Fun} {d : B → G} {θ : Character P Γ → G}

theorem mixed_inl {N : Type} [AddCommMonoid N] (l : List G) (f : G × N → ℝ) : mixed l (fun a => f (a, 0)) = mixed (l.map (·, 0)) f :=
  (mixed_map (.inl G N) l f).symm

theorem commute_matrix {Φ} (h : D.Commutes L y Φ) (p r c) : Commute Φ (matrix L D y p r c) := by
  have e (s) : L.left D.i s = MulOpposite.op D.i • s := Jets.Fun.ext fun z =>
    ((Jets.Off.of_on D.on_i (by simp)).left_apply ..).trans (D.on_i.central _)
  let R := Subring.centralizer {Φ}
  have m {a} (h : Commute Φ a) : a ∈ R := fun _ e => e ▸ h
  have k (b) := h.point b p.flavour
  let Q (b) : Isogeny.Pt R := ⟨⟨_, m (k b _ (.inl rfl))⟩, ⟨_, m (k b _ (.inr (.inl rfl)))⟩, ⟨_, m (k b _ (.inr (.inr rfl)))⟩⟩
  have := ((Q p.a).segre ((Q p.b).turn ⟨L.left D.i ^ p.n, m (.pow_right (LinearMap.ext (by simp [e])) _)⟩) r c).2 Φ rfl
  rwa [← R.subtype_apply, World.map_segre] at this

theorem commutes_x (F : D.Fits L y T d) (u : P → Clˣ) (k) : D.Commutes L y ((finePoint L.toJets u).x k) := by
  rw [finePoint_x]; exact TwistData₂.commutes_fine y F.avoid _ _

variable [Fintype B] [Fintype J]

variable (D y T d) in
structure Realises (p : Pencil B) (e : G × (J →₀ ℕ)) (q : Fin 2 → L.End) : Prop where
  affine : IsAffine (count D y T d) e
  commutes (k) : D.Commutes L y (q k)
  deg : ∃ μ, ∀ r c, HasDeg (T · ⊓ D.solutions (UnitBallSubring₆ K) L.toJets (y ·)) (matrix L D y p r c) μ
  ker (b) (s : Fin 2 → L.Fun) : (∀ c, s c ∈ T b ⊓ D.solutions _ L.toJets (y ·)) → act (matrix L D y p) s = 0 → ∑ c, q c (s c) = 0
  onto (a) : ∀ s ∈ (twisted D y T d).uncurry (a + e + e), ∃ r : Fin 2 → L.Fun, (∀ c, r c ∈ (twisted D y T d).uncurry (a + e)) ∧ ∑ c, q c (r c) = s

variable (F : D.Fits L y T d)
include F

theorem realises_pencil (i) : Realises D y T d (D.pencil i) (0, .single i 1) (D.z L.toJets (y ·) i) where
  affine := affine_pencil F i
  commutes := TwistData₂.commutes_z y F.avoid i
  deg := ⟨_, fun r c _ _ m => ⟨F.deg_segre i r c m.1, mem_solutions.2 fun b => solves (TwistData₂.commutes_segre y F.avoid i r c) (mem_solutions.1 m.2 b)⟩⟩
  ker _ s _ (e : act (D.segre L.toJets (y ·) i) s = 0) := by simpa [TwistData₂.z, add_add_add_comm] using congr($e 0 + L.left (D.t i) ($e 1))
  onto a s m := by
    obtain ⟨u, a, v, b, e⟩ := (mem_spread_succ fun _ _ => (TwistData₂.commutes_z y F.avoid _ _).z).1 m
    rw [Prod.fst_add, add_zero] at a b
    exact ⟨![u, v], Fin.forall_fin_two.2 ⟨a, b⟩, (Fin.sum_univ_two _).trans e⟩

theorem affine_count {u : P → Clˣ} {μ} (n : IsNet T (finePoint L.toJets u).x μ) (c) : IsAffine (fun a => count D y T d (a, c)) μ := by
  simpa only [count] using affine_net (F.twist_net n (commutes_x F u) c) (twisted_ne_top F · c)

theorem mixed_plain {l : List B} (n : l.Nodup) (u : ∀ b, b ∈ l) :
    mixed (l.map d) (fun a => (latticeDim (T (a + D.margin d))).toReal) = 2 ^ l.length * mixed (l.map (d ·, 0)) (count D y T d) := by
  have := count_halves F n u
  rw [IsAffine.mixed_nsmul fun k => affine_net ((F.net k).shift _) fun _ => F.finite _, IsAffine.mixed_nsmul fun k => affine_count F (F.net k) 0] at this
  refine mul_left_cancel₀ (by positivity) (this.trans ?_)
  rw [← mul_assoc, ← mul_pow, mixed_inl, List.map_map, Function.comp_def]; norm_num

variable (net : ∀ u : Character P Γ, IsNet T (finePoint L.toJets u).x (θ u))

include net in
theorem affine_theta (u) : IsAffine (count D y T d) (θ u, 0) := fun (a, c) => by
  simpa only [Prod.mk_add_mk, add_zero] using affine_count F (net u) c a

include net in
theorem realises_source {a b} (n : a ≠ b) {e : ℤ} (h : e ∈ ({1, -1} : Finset ℤ)) :
    Realises D y T d (sourcePencil n e) (θ (y a * y b ^ e), 0) (finePoint L.toJets ⇑(y a * y b ^ e)).x where
  affine := affine_theta F net _
  commutes := commutes_x F _
  deg := ⟨θ (y a * y b ^ e) + θ (y a * y b ^ (-e)), fun r c _ s m => by
    rw [Module.End.smul_def, matrix_source F.avoid n h (mem_solutions.1 m.2), ← add_assoc]
    exact ⟨(net _).deg r ((net _).deg c m.1), mem_solutions.2 fun b => solves (commutes_x F ..) (solves (commutes_x F ..) (mem_solutions.1 m.2 b))⟩⟩
  ker g s m z := (kosExact_end.1 ((net (y a * y b ^ (-e))).exact (g + θ (y a * y b ^ e)))).eq_zero
    (sum_mem fun c _ => ((net _).deg c).mem (m c).1 (by simp)) fun r => by
      simpa only [act_apply, matrix_source F.avoid n h (mem_solutions.1 (m _).2), map_sum, Pi.zero_apply] using congrFun z r
  onto g s m := by
    generalize y a * y b ^ e = u at m ⊢
    simp only [Function.uncurry, Prod.fst_add, Prod.snd_add, add_zero] at m ⊢
    refine ((kosExact_end.1 ((F.twist_net (net u) (commutes_x F u) g.2).exact g.1)).top (x := s) ?_).imp fun r => .imp_left fun k c => ?_
    · rwa [add_assoc g.1, ← two_nsmul] at m
    · simpa using k c

variable [DecidableEq B] {t} (A : AreCopies t (toOp D.i) fun b => (D.u b).map toOp) (fair : ∀ a, ∃ j ρ, IsNefApproximable j ρ ∧ T a ≤ L.lat j ρ)
include A fair

theorem mixed_eq_zero (four : Fintype.card B = 4) {p : Fin 4 → Pencil B} {e : Fin 4 → _} (R : ∀ k, ∃ q, Realises D y T d (p k) (e k) q) {w : B → ℂ} (n : w ≠ 0)
    (h : ∀ j, w (p j).a = .I ^ (p j).n * w (p j).b) : mixed (.ofFn e) (count D y T d) = 0 := by
  choose q R using R
  obtain ⟨b, l⟩ := twisted_le F (∑ k, e k).1 (∑ k, e k).2
  obtain ⟨j, ρ, f, m⟩ := fair b
  obtain ⟨C, c⟩ := exists_latticeDim_le L (Set.countable_iUnion D.countable) (Set.disjoint_iUnion_left.2 F.avoid).symm (D.on_i.mono (Set.empty_subset _))
    (fun b a m => (D.on_u b a m).mono (Set.subset_iUnion ..)) (fun b => (finePoint L.toJets (y b)).x)
    (by simp only [finePoint_x]; exact fun _ _ _ _ => Jets.commute_fine_fine ..) (by simp only [finePoint_x]; exact fun _ o _ _ => o.commute_fine ..) f
  refine tendsto_nhds_unique (IsAffine.tendsto (List.forall_mem_ofFn_iff.2 fun k => (R k).affine)) (squeeze_zero (fun _ => by unfold count; positivity)
    (fun k => ?_) (mul_zero (C : ℝ) ▸ (tendsto_hilbert four n h).const_mul (C : ℝ)))
  rw [List.length_ofFn, List.sum_ofFn, ← mul_div_assoc]
  obtain _ | k := k; · simp
  have r := A.rank_le (fun j : Fin (k * 4) => p j.modNat) 0
  have s : ∑ j : Fin (k * 4), e j.modNat = k • ∑ j, e j := (finProdFinEquiv.symm.sum_comp (e ·.2)).trans (by simp only [Fintype.sum_prod_type, Fin.sum_const])
  have := latticeDim_le_kron (T := fun a => (twisted D y T d).uncurry (a + ∑ j, e j)) (fun _ => twisted_le F _ _) (e := fun j : Fin (k * 4) => e j.modNat)
    (fun j => (R j.modNat).deg) (fun i _ k => commute_matrix ((R i.modNat).commutes k) _) (fun j => (R j.modNat).ker) (fun j a => by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j.modNat), add_right_comm, ← add_assoc]; exact (R _).onto _) 0
  simp only [zero_add, s, ← succ_nsmul] at this
  gcongr
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg C.cast_nonneg ((Real.iSup_nonneg fun _ => rk_nonneg _).trans r)) (this.trans ?_)
  refine (latticeDim_mono (map_mono (pi_mono fun _ _ => (l.trans inf_le_left).trans m))).trans ((c _).trans ?_)
  rw [ENNReal.ofReal_mul C.cast_nonneg, ENNReal.ofReal_natCast]; gcongr; exact r

theorem mixed_four (four : Fintype.card B = 4) {p₀ p₁ p₂ p₃ e₀ e₁ e₂ e₃ q₀ q₁ q₂ q₃} (r₀ : Realises D y T d p₀ e₀ q₀) (r₁ : Realises D y T d p₁ e₁ q₁)
    (r₂ : Realises D y T d p₂ e₂ q₂) (r₃ : Realises D y T d p₃ e₃ q₃) {w : B → ℂ} (n : w ≠ 0) (h : ∀ p ∈ [p₀, p₁, p₂, p₃], w p.a = .I ^ p.n * w p.b) :
    mixed [e₀, e₁, e₂, e₃] (count D y T d) = 0 := by
  rw [show [e₀, e₁, e₂, e₃] = .ofFn ![e₀, e₁, e₂, e₃] from rfl]
  refine mixed_eq_zero F A fair four (p := ![p₀, p₁, p₂, p₃]) ?_ n (by simpa [Fin.forall_fin_succ] using h)
  simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  exact ⟨⟨_, r₀⟩, ⟨_, r₁⟩, ⟨_, r₂⟩, ⟨_, r₃⟩, (·.elim0)⟩

variable {b : Fin 2 × Fin 2 ≃ B} {i : Fin 2 → J} (h : ∀ k, (D.pencil (i k)).a = b (k, 0) ∧ (D.pencil (i k)).b = b (k, 1) ∧ (D.pencil (i k)).n = 1)
include net h

theorem linked_eq_zero {k l s t} (ms : s ∈ ({1, -1} : Finset ℤ)) (mt : t ∈ ({1, -1} : Finset ℤ)) {w : ℂ}
    (e : w * .I = .I ^ (2 * s.toNat) * ![.I, 1] k ∧ w = .I ^ (2 * t.toNat) * ![.I, 1] l) : mixed [(0, .single (i 0) 1),
      (θ (y (b (0, 0)) * y (b (1, k)) ^ s), 0), (θ (y (b (0, 1)) * y (b (1, l)) ^ t), 0), (0, .single (i 1) 1)] (count D y T d) = 0 := by
  refine mixed_four F A fair (by simp [← Fintype.card_congr b]) (realises_pencil F (i 0)) (realises_source F net (a := b (0, 0)) (b := b (1, k)) (by simp) ms)
    (realises_source F net (a := b (0, 1)) (b := b (1, l)) (by simp) mt) (realises_pencil F (i 1))
    (w := fun x => ![w, 1] (b.symm x).1 * ![.I, 1] (b.symm x).2) (Function.ne_iff.2 ⟨b (1, 1), by simp⟩) ?_
  simpa [h, mul_comm w] using e

theorem determinant_count (n : i 0 ≠ i 1) (E : ∀ k, θ (y k) = d k)
    (par : ∀ u v, θ (u * v) + θ (u / v) = 2 • (θ u + θ v)) :
    determinant (fun k l => y (b (k, l))) (fun u v => mixed [(0, .single (i 0) 1), (θ u, 0), (θ v, 0), (0, .single (i 1) 1)] (count D y T d)) =
      -4 * mixed ([b (0, 0), b (0, 1), b (1, 0), b (1, 1)].map (d ·, 0)) (count D y T d) := by
  let c (m n) : J →₀ ℕ := .single (i 0) m + .single (i 1) n
  rw [determinant_eq (fun m n a => count D y T d (a, c m n)) θ _ _ (fun _ _ u => affine_count F (net u) _) (by simp only [par, implies_true]) (fun m a => ?_) (fun m a => ?_)
    (fun u v => ?_) fun s m => ?_]
  · simp only [E, c, Finsupp.single_zero, add_zero, mixed_inl _ (count D y T d), List.map]
  · simpa only [c, h, E, add_comm (Finsupp.single (i 0) _), Finsupp.single_zero, add_zero] using
      count_segre F (i := i 0) (c := .single (i 1) m) (by simp [n]) rfl a
  · simpa only [c, h, E, Finsupp.single_zero, add_zero] using count_segre F (i := i 1) (c := .single (i 0) m) (by simp [n]) rfl a
  · simp only [mixed, fwdDiff, c, Pi.sub_apply, Prod.mk_add_mk, zero_add, add_zero, Finsupp.single_zero, add_comm (Finsupp.single (i 1) _), Prod.mk_zero_zero]
    ring
  have e : s = 1 ∨ s = -1 := by simpa using m
  refine ⟨linked_eq_zero F net A fair h m m (w := -s) ?_, linked_eq_zero F net A fair h m (by grind) (w := s * .I) ?_⟩ <;>
    obtain rfl | rfl := e <;> simp

end SteinbergRankThree.Isogeny.Leading
