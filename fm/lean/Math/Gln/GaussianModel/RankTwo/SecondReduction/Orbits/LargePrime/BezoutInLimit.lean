import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.Polynomials
import Gln.GaussianModel.RankTwo.Points.Line.JetConditions

noncomputable section
namespace RankTwoForms.Points.Far
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology RankTwoForms.Integers.Orbits Polynomial Finset Line
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {ι κ α : Type} [Finite ι] [Finite κ]

theorem excess_finset_inf_inf_le_sum {L : Lin} [Ranked L] (s : Finset α) (Y Z : α → L.Sub κ) : exc (s.inf Y) (s.inf Z) ≤ ∑ a ∈ s, exc (Y a) (Z a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [inf_cons, inf_cons, sum_cons]; grw [excess_inf_inf, ih]

theorem affine_mem_cond {L : Lin} [Ranked L] {Q : Width τ} [Q.Linear] (𝒜 : Acts Q Adm L) {Y : L.Sub Unit} (o : 𝒜.Stable Y) {s : Finset α} {c : α → Qbar}
    (inj : c.Injective) {ε : ℝ} (z : 0 ≤ ε) {x} (h : ∀ j ∈ s, x ∈ condition 𝒜 κ (-c j) ε Y) : 𝒜.affine κ (-1) 0 x ∈ 𝒜.cond κ (Q.equation s c fun _ => ε) Y := by
  refine Lin.Map.mem_preimage.2 ((𝒜.rem_equation_mem_iff (by simp) (fun _ _ => z) (fun _ _ _ _ n => distinct_adm.2 (inj.ne n)) o).2 fun j m => ?_)
  have q (a) : IsMonic Adm Q (Q.root a ε) ε := .root (.adm _) z
  have k := 𝒜.oper_mem (κ' := κ) ((q (c j)).rem.comp (.affine (.adm (-1)) (.adm 0))) o ((𝒜.jet_mem_iff (.adm _) z o).1 ((mem_condition 𝒜).1 (h j m)))
  rw [𝒜.oper_rem ((q (c j)).rem.comp (.affine (.adm (-1)) (.adm 0))) (q _)] at k
  rw [𝒜.jet_mem_iff (.adm _) z o, Acts.rem, 𝒜.oper_affine (q _).rem (.adm _) (.adm _)]
  convert k using 3
  funext i p
  refine (modByMonic_eq_of_dvd_sub ((q _).monic i) ?_).symm
  obtain ⟨r, e⟩ := dvd_modByMonic_sub p (Q.root (-c j) ε i)
  rw [← sub_comp, e, mul_comp, Width.root, Width.root, pow_comp]
  exact (pow_dvd_pow_of_dvd ⟨-1, by simp; ring⟩ _).mul_right _

variable {L : Lin} [World L] {W : AllFields τ L}

theorem excess_cells_le {Q : Width τ} [Q.Linear] (Φ : Frame W Q) {A : Qbar → L.Sub Unit} {B : α → L.Sub Unit} (oA : ∀ z, On Φ.sitesᶜ (A z))
    (oB : ∀ a, On Φ.sitesᶜ (B a)) {s : Finset α} {c : α → Qbar} {J : α → Finset FldInt} {o : α → ℝ} {v M r ε η : ℝ} (z : 0 ≤ v) (p : 0 < ε) (e : 0 ≤ η)
    (l : ∀ a ∈ s, o a ∈ Set.Icc 0 ε) (m : ∑ a ∈ s, #(J a) * o a ≤ M) (n : ∀ a ∈ s, ∀ j ∈ J a, dist (A (-(c a + intEmb j))) (B a) ≤ η)
    (h : ∀ (S : Finset Qbar) e, Jets S id e ε → ∑ z ∈ S, e z ≤ M → rankOn Φ.toActs κ v ⊤ A S id e ≤ r) :
    exc (Φ.polys κ v) (s.inf fun a => Φ.cond κ (Q.equation (J a) (fun j => c a + intEmb j) fun _ => o a) (B a)) ≤ r + M * η := by
  classical
  let T := s.sigma J
  let f (x : Σ _ : α, FldInt) := -(c x.1 + intEmb x.2)
  have k (z) (m : z ∈ T.image f) : ∃ t, (∃ x ∈ T, f x = z ∧ o x.1 = t) ∧ ∀ x ∈ T, f x = z → o x.1 ≤ t := by
    obtain ⟨x, a, b⟩ := exists_max_image {x ∈ T | f x = z} (o ·.1) (fiber_nonempty_iff_mem_image.2 m)
    exact ⟨_, ⟨x, (mem_filter.1 a).1, (mem_filter.1 a).2, rfl⟩, fun y u v => b y (mem_filter.2 ⟨u, v⟩)⟩
  choose! t a b using k
  have l' (x) (m : x ∈ T) := l _ (mem_sigma.1 m).1
  have u (z) (m : z ∈ T.image f) : t z ∈ Set.Icc 0 ε := let ⟨x, m, _, e⟩ := a z m; e ▸ l' x m
  replace m : ∑ x ∈ T, o x.1 ≤ M := by simpa [T, sum_sigma] using m
  specialize h (T.image f) t ⟨Set.injOn_id _, p, fun z m => (u z m).1, fun z m => (u z m).2⟩ <| le_trans (by
    rw [← sum_fiberwise_of_maps_to (s := T) fun _ => mem_image_of_mem f]
    refine sum_le_sum fun z m => ?_
    obtain ⟨x, m, e, k⟩ := a z m
    exact k ▸ single_le_sum (f := fun x : Σ _ : α, FldInt => o x.1) (fun x m => (l' x (mem_filter.1 m).1).1) (mem_filter.2 ⟨m, e⟩)) m
  let Z := T.inf fun x => condition Φ.toActs κ (f x) (o x.1) (B x.1)
  have near : exc (conditions Φ.toActs κ A (T.image f) id t) Z ≤ M * η := calc
    _ ≤ exc (T.inf fun x => condition Φ.toActs κ (f x) (o x.1) (A (f x))) Z := excess_mono₃ (Finset.le_inf fun x m =>
      (Finset.inf_le (mem_image_of_mem f m)).trans (condition_anti _ (.adm _) (Φ.stable (oA _)) (b _ (mem_image_of_mem f m) x m rfl))) le_rfl
    _ ≤ ∑ x ∈ T, o x.1 * η := (excess_finset_inf_inf_le_sum ..).trans (sum_le_sum fun x m => (excess_condition_le Φ (oA _) (oB _) (l' x m).1).trans
      (mul_le_mul_of_nonneg_left ((excess_le_dist₂ ..).trans (n _ (mem_sigma.1 m).1 _ (mem_sigma.1 m).2)) (l' x m).1))
    _ ≤ _ := by rw [← sum_mul]; gcongr
  rw [rankOn, show (⊤ : L.Sub Unit).pow κ = ⊤ by ext; simp, inf_top_eq] at h
  refine le_trans (excess_mono₃ (fun x m => ?_) ?_) (((Φ.affine κ (-1) 0).excess_image_le₄ (Φ.polys κ v) Z).trans ((excess_triangle₄ ..).trans (add_le_add h near)))
  · exact Lin.Map.mem_image.2 ⟨_, Φ.affine_mem_polys (.adm (-1)) (.adm 0) z m, by simp [Φ.affine_affine]⟩
  · exact Lin.Map.image_le_iff.2 fun x k => Lin.Map.mem_preimage.2 <| Lin.Sub.mem_finsetInf.2 fun a m => affine_mem_cond _ (Φ.stable (oB a))
      ((add_right_injective _).comp intEmb_injective) (l a m).1 fun j n => Lin.Sub.mem_finsetInf.1 k ⟨a, j⟩ (mem_sigma.2 ⟨m, n⟩)

variable [Sheaves L] [Places L] {F : Far W} [F.Principal] [Countable F.I]

theorem lim_preimage_le {u : F.I → L.Map ι κ} {f : F.K.Map ι κ} (e : f.graph = F.limit.lim fun i => (u i).graph) (Y : F.I → L.Sub κ) :
    (F.limit.lim fun i => (u i).preimage (Y i)) ≤ f.preimage (F.limit.lim Y) := fun x m => by
  rw [ValuedLimit.lim, ultralimit_graph] at e
  rw [ValuedLimit.lim, ultralimit_preimage] at m
  exact Lin.Map.mem_preimage.2 ((reduces_iff_graph.2 e.symm).mapsTo (fun _ => Lin.Map.mem_preimage.1) x m)

theorem IsLimit.polys {Q : F.I → Width τ} {hQ} {Φ : ∀ i, Frame W (Q i)} {𝒜 : Ordinary (widthAlong F.𝒰 F.q Q hQ) F.Integral F.K} (h : F.IsLimit Φ 𝒜)
    [(widthAlong F.𝒰 F.q Q hQ).Linear] [∀ i, (Q i).Linear] {v : ℝ} (z : 0 ≤ v) : 𝒜.polys κ v = F.limit.lim fun i => (Φ i).polys κ v := by
  refine eq_of_le_of_rk_le ?_ (F.limit.rk_lim_le (.of_forall fun i => by rw [Acts.rk_polys_eq_min _ z, Acts.rk_polys_eq_min _ z]))
  simp only [Acts.polys, Acts.cut, Acts.jet, Lin.Map.range, Lin.Map.image, Lin.Sub.relImage_top]
  rw [h.oper (.jet .zero _)]
  exact F.limit.map_lim_le ..

theorem modulus_at (a J ε i) :
    (fun n => F.modulus a J ε (i, n)) = ((Width.N τ).times (F.q i)).equation (J i) (fun j => a i + intEmb j) fun _ => ε / (F.q i : ℕ) := funext fun n => by
  simp only [F.modulus_eq, Width.equation, Width.root, Width.len, Width.times_val, Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ (F.q_pos i).ne']

theorem Polys.lim_cond_le (P : F.Polys) {m t} (h : IsMonic F.Integral F.high m t) (Y : F.I → L.Sub Unit) :
    (F.limit.lim fun i => (P.frames i).cond κ (fun n => m (i, n)) (Y i)) ≤ P.high.cond κ m (F.limit.lim Y) := by
  have := lim_preimage_le (P.isLimit_high.oper (κ := κ) (κ' := κ) h.rem) fun i => (Y i).pow κ
  rwa [ValuedLimit.lim_pow] at this

theorem Polys.rankLe_of_primes (P : F.Polys) {A : F.I → G × Qbar → L.Sub Unit} {g : G} {v M M' r r' ε : ℝ} (o : ∀ i z, On P.low.sitesᶜ (A i z))
    (z : 0 ≤ v) (p : 0 < ε) (hM : 0 < M') (lM : M < M') (lr : r < r')
    (near : ∀ η > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ i in F.𝒰, ∀ (θ : Adele) (j : FldInt) z, ‖j * (F.p i).inv - θ‖ ≤ δ →
      dist (A i (g * fricke, -(z + intEmb j))) (A i (g * slide θ * fricke, -z)) ≤ η)
    (h : ∀ (κ : Type) [Finite κ], ∀ᶠ i in F.𝒰, ∀ (S : Finset Qbar) e, Jets S id e (ε / (F.q i : ℕ)) → ∑ z ∈ S, e z ≤ M' →
      rankOn (P.frames i).toActs κ v ⊤ (fun z => A i (g * fricke, z)) S id e ≤ r) :
    P.RankLe (fun z => F.limit.lim fun i => A i (z i)) g v M r' ε := by
  have pos := div_pos (sub_pos.2 lr) hM
  filter_upwards [near _ pos] with δ near κ _ α s x f m
  have k : ∀ᶠ i in F.𝒰, ∑ a ∈ s, (x a).order * (#((x a).set i) / (F.q i : ℕ)) < M' :=
    (tendsto_finsetSum s fun a m => Tendsto.const_mul _ (f a m).density).eventually_lt_const (m.trans_lt lM)
  rw [P.isLimit_high.polys z]
  refine (excess_mono₃ le_rfl (Finset.le_inf fun a m => ?_)).trans (F.limit.excess_lim_le₂ (Y := fun i => s.inf fun a => (P.frames i).cond κ
    (fun n => F.modulus (x a).origin (x a).set (x a).order (i, n)) (A i (F.dir (g * slide (x a).angle) (x a).origin i))) ?_)
  · refine le_trans ?_ (P.lim_cond_le (F.isMonic_modulus (f a m).int (f a m).density (f a m).order.1) _)
    exact F.limit.lim_le_lim fun i => Finset.inf_le m
  filter_upwards [near, h κ, k, (eventually_all_finset s).2 fun a m => (f a m).near] with i near h k n
  have q := F.q_pos i
  have := excess_cells_le (κ := κ) (P.frames i) (A := fun z => A i (g * fricke, z)) (s := s) (c := fun a => (x a).origin i) (J := fun a => (x a).set i) (o := fun a => (x a).order / (F.q i : ℕ))
    (B := fun a => A i (F.dir (g * slide (x a).angle) (x a).origin i)) (fun _ => P.sites_frames i ▸ o i _) (fun _ => P.sites_frames i ▸ o i _) z (div_pos p q) pos.le
    (fun a m => ⟨div_nonneg (f a m).order.1 q.le, div_le_div_of_nonneg_right (f a m).order.2 q.le⟩) ((sum_congr rfl fun _ _ => by ring).trans_le k.le)
    (fun a m j k => near _ _ _ (n a m j k)) h
  rw [mul_div_cancel₀ _ hM.ne', add_sub_cancel] at this
  simpa only [modulus_at] using this

end RankTwoForms.Points.Far
