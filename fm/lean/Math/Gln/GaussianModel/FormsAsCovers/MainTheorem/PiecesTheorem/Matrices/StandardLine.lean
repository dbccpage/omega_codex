import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Presentation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Jets

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over RamanujanBound Matrix
open Free (act act_act)
open Fintype (card)

variable {K F Ω α β γ : Type} [OpField K] [OpField F] [OpField Ω] [Fintype α] [Fintype β] [Fintype γ] {u v w : ℝ × ℝ} {D : ℝ}

variable (K) in
theorem exists_single [Consts K F] (y : Matrix α β F) : letI γ := Option (α ⊕ β); letI := Classical.decEq γ
    ∃ (x : F) (A : Matrix α γ K) (B : Matrix γ β K) (C : Matrix γ α K) (D : Matrix β γ K),
      A.map (emb K F) * diagonal (fun _ : γ => x) * B.map (emb K F) = y ∧ C.map (emb K F) * y * D.map (emb K F) = diagonal fun _ => x := by
  let _ := Classical.decEq (Option (α ⊕ β))
  obtain ⟨z, ez⟩ : ∃ z, (1 : Matrix (Option (α ⊕ β)) (Option (α ⊕ β)) F).submatrix id (some ∘ .inl) * y * (1 : Matrix (Option (α ⊕ β)) (Option (α ⊕ β)) F).submatrix (some ∘ .inr) id = z := ⟨_, rfl⟩
  obtain ⟨e, P, -, -, full, -, ap⟩ := Mx.exists_full (k := K) (ι := Option (α ⊕ β)) fun i j => z i j
  have comm {c : K} (h : c ⫫ fun i j => z i j) (i j) : Commute (emb K F c) (z i j) := ((emb K F).apart (h.imp fun _ h => ⟨h.1, (h.2.apply i).apply j⟩)).commute
  have k := (P.map (emb K F)).swap_conj (a := z) fun i j l => ⟨comm (ap l).1 i j, comm (ap l).2 i j⟩
  have s : P.swap.map (emb K F) = (P.map (emb K F)).swap := Matrix.ext fun _ _ => map_mul (emb K F) _ _
  refine ⟨_, (1 : Matrix (Option (α ⊕ β)) (Option (α ⊕ β)) K).submatrix (some ∘ .inl) id * P.swap, P.swap * (1 : Matrix (Option (α ⊕ β)) (Option (α ⊕ β)) K).submatrix id (some ∘ .inr),
    P.swap * (1 : Matrix (Option (α ⊕ β)) (Option (α ⊕ β)) K).submatrix id (some ∘ .inl), (1 : Matrix (Option (α ⊕ β)) (Option (α ⊕ β)) K).submatrix (some ∘ .inr) id * P.swap, ?_, .trans ?_ k⟩
  all_goals simp only [Matrix.map_mul, s, ← submatrix_map, Matrix.map_one _ (map_zero (emb K F)) (map_one _), ← k]
  · have t {ι : Type} (x : Matrix (Option (α ⊕ β)) ι F) : (P.map (emb K F)).swap * ((P.map (emb K F)).swap * x) = x := by rw [← Matrix.mul_assoc, (full.map _).swap_swap, Matrix.one_mul]
    classical simp only [Matrix.mul_assoc, t]; ext i j; simp [← ez, mul_apply, one_apply]
  · simp only [← ez, Matrix.mul_assoc]

structure Standard.Jets [Consts K F] {S : Exchange K F} {φ : F →ₒ Ω} {R} (W : Standard S φ R) (D : ℝ) (y : Up Ω) (z : Up F) : Prop where
  mem : y ∈ W.wide D
  lies : Lies Rᶜ y
  poly : S.IsPoly (D, D) z
  eq {n : ℝ} : D ≤ n → ∀ x, W.κ n (W.act (n - D) n y x) = z • W.κ _ x

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] {a b c : Deg H} {M : Y.Mod H} (L : Flat fun _ => M)

theorem act_sum {s : α → Y.flat.Fn} (m : ∀ i, s i ∈ Y.wideSec ↑(b - a)) (x) : act L a b (∑ i, s i) x = ∑ i, act L a b (s i) x := by
  let f : Y.wideSec ↑(b - a) →+ L.mod.obj b := .mk' (act L a b · x) fun s t => Subtype.ext <| (Free.act_val L (s + t).2 x).trans <|
    ((congrArg (· *ᵥ x.1) (L.limit.add s.2 t.2)).trans (add_mulVec ..)).trans (congrArg₂ _ (Free.act_val L s.2 x) (Free.act_val L t.2 x)).symm
  simpa only [f, AddMonoidHom.mk'_apply, AddSubgroup.val_finsetSum] using map_sum f (fun i => ⟨_, m i⟩) .univ

omit [Fintype α] in
theorem blocks_mul {y : Matrix α β Y.flat.Fn} {z : Matrix β γ Y.flat.Fn} (p : ∀ i j, y i j ∈ Y.wideSec ↑(c - b)) (q : ∀ i j, z i j ∈ Y.wideSec ↑(b - a)) :
    blocks (act L a c <| (y * z) · ·) = blocks (act L b c <| y · ·) ∘ₗ blocks (act L a b <| z · ·) := LinearMap.ext fun x => funext fun i => by
  simp only [LinearMap.comp_apply, blocks_apply, mul_apply, act_sum L fun _ => Y.wide.mul_mem_sub (q _ _) (p _ _), map_sum, act_act L (q _ _) (p _ _)]; exact Finset.sum_comm

theorem len_const {α' β' : Type} [Fintype α'] [Fintype β'] (A : Matrix α' α Y.flat.C) (B : Matrix β β' Y.flat.C) {y : Matrix α β Y.flat.Fn} (m : ∀ i j, y i j ∈ Y.wideSec ↑(b - a)) {z}
    (e : A.map (emb _ Y.flat.Fn) * y * B.map (emb _ Y.flat.Fn) = z) (const : ∀ (a : Deg H) (c : Y.flat.C), emb _ Y.flat.Fn c ∈ Y.wideSec ↑(a - a)) :
    (∀ i j, z i j ∈ Y.wideSec ↑(b - a)) ∧ len (blocks (act L a b <| z · ·)) ≤ len (blocks (act L a b <| y · ·)) := by
  have k (i j) : (A.map (emb _ Y.flat.Fn) * y) i j ∈ Y.wideSec ↑(b - a) := by rw [mul_apply]; exact sum_mem fun _ _ => Y.wide.mul_mem_sub (m _ _) (const b _)
  subst e
  refine ⟨fun i j => by rw [mul_apply]; exact sum_mem fun _ _ => Y.wide.mul_mem_sub (const a _) (k _ _), ?_⟩
  rw [blocks_mul L (z := B.map (emb _ Y.flat.Fn)) k fun _ _ => const a _, blocks_mul L (y := A.map (emb _ Y.flat.Fn)) (fun _ _ => const b _) m]; exact (len_comp ..).1.trans (len_comp ..).2.1

def PermutationTwist.pi (g : 𝔖) (α N : Type) [AddCommGroup N] : PermutationTwist g (α → N) ≃+ (α → PermutationTwist g N) := .refl _

namespace NearSectionPair
variable {S : Exchange Y.C F} (T : NearSectionPair H S)

def IsEven : Prop := ∀ ⦃u v y⦄, 0 ≤ v → 0 ≤ u → y ∈ Y.wideSec (T.deg u) → len (act L (T.deg v) (T.deg (v + u)) y) ∈ Set.Icc (‖y‖ * area v) (‖y‖ * area (v + u))

theorem wide_sub {m n : ℝ} {y} : y ∈ Y.wideSec (T.deg (n - m, n - m)) ↔ y ∈ Y.wideSec ↑(T.deg (n, n) - T.deg (m, m)) := by rw [← map_sub]; rfl

variable {T L}

theorem IsEven.blocks (h : T.IsEven L) {y : Matrix α β Y.flat.Fn} {m n : ℝ} (p : 0 ≤ m) (l : m ≤ n) (k : ∀ a b, y a b ∈ Y.wideSec (T.deg (n - m, n - m))) :
    len (blocks (act L (T.deg (m, m)) (T.deg (n, n)) <| y · ·)) ∈ Set.Icc (Mx.rk y * m ^ 2) (Mx.rk y * n ^ 2) := by
  let _ := Classical.decEq (Option (α ⊕ β))
  obtain ⟨x, A, B, C, D, e, f⟩ := exists_single Y.flat.C y
  have const (a : Deg H) (c : Y.flat.C) : emb _ Y.flat.Fn c ∈ Y.wideSec ↑(a - a) := by simpa using T.emb_mem c
  obtain ⟨mem, le⟩ := len_const L C D (T.wide_sub.1 <| k · ·) f const
  have zero (x) : act L (T.deg (m, m)) (T.deg (n, n)) 0 x = 0 := by simpa using act_sum L (α := Empty) (b := T.deg (n, n)) (s := 0) nofun x
  rw [← le.antisymm (len_const L A B mem e const).2, show Yoneda.blocks _ = .piMap fun _ => act L (T.deg (m, m)) (T.deg (n, n)) x from LinearMap.ext fun v => funext fun i => by
      rw [blocks_apply, Fintype.sum_eq_single i fun j n => by rw [diagonal_apply_ne' _ n, zero], diagonal_apply_eq]; rfl, len_piMap,
    le_antisymm ((congrArg Mx.rk e).ge.trans ((Mx.rk_mul_le_left ..).trans (Mx.rk_mul_le_right ..))) ((congrArg Mx.rk f).ge.trans ((Mx.rk_mul_le_left ..).trans (Mx.rk_mul_le_right ..))),
    Mx.rk_diagonal, Finset.sum_mul, Finset.sum_mul]
  specialize h (v := (m, m)) (u := (n - m, n - m)) ⟨p, p⟩ ⟨sub_nonneg.2 l, sub_nonneg.2 l⟩ (T.wide_sub.2 (mem none none))
  rw [diagonal_apply_eq, show ((m, m) + (n - m, n - m) : ℝ × ℝ) = (n, n) by simp, area_diag p, area_diag (p.trans l)] at h
  exact ⟨Finset.sum_le_sum fun _ _ => h.1, Finset.sum_le_sum fun _ _ => h.2⟩

variable [Serves Y.C F] (R : T.Trivial L) (h : T.IsEven L)

omit [Serves Y.C F] in
theorem Trivial.jets_one (p : 0 ≤ u) : R.Jets u (act L · · 1) 1 := ⟨p, fun v w z e => R.ext z _ fun s x m => by
  have k := R.act_val s (z := 1) (e ▸ add_nonneg z p) (Pads.IsPoly.one.mono p) ((map_one (up T.ι)).symm ▸ Y.wide.one (T.nonneg p)) e.le m
  rw [map_one, one_smul, S.Θ_Θ m] at k; rwa [one_smul]⟩

def Trivial.standard : Standard S T.ι T.reserved where
  wide D := Y.wideSec (T.deg (D, D))
  mono _ _ l := wideSec_mono (T.mono (Prod.mk_le_mk.2 ⟨l, l⟩))
  poly p := T.poly_mem ⟨p, p⟩
  Γ n := PermutationTwist S.γ (L.mod.obj (T.deg (n, n)))
  act _ _ y := PermutationTwist.map (K := Up Y.C) _ (act L _ _ y)
  act_act p q := act_act L (T.wide_sub.1 p) (T.wide_sub.1 q)
  act_add {m n y z} p q := LinearMap.ext fun x => by
    simpa only [Fin.sum_univ_two] using! act_sum L (s := ![y, z]) (Fin.forall_fin_two.2 ⟨T.wide_sub.1 p, T.wide_sub.1 q⟩) x
  even {α β} _ _ y m n p l k := Set.mem_of_eq_of_mem (congrArg ENNReal.toReal (Eq.trans (by
    refine Free.Rk_transport (.refl (Up Y.C)) (N := α → PermutationTwist S.γ (L.mod.obj (T.deg (n, n)))) (M := PermutationTwist S.γ (α → L.mod.obj (T.deg (n, n)))) (PermutationTwist.pi ..) (fun _ _ => rfl) (fun x => exists_congr fun v => Eq.congr_left ?_) fun _ => .rfl
    exact funext fun i => (blocks_apply ..).trans (blocks_apply (act L _ _ <| y · ·) v i).symm) (PermutationTwist.Rk_sub S.γ (blocks (act L _ _ <| y · ·)).range ⊥))) (h.blocks p l k)
  κ n := R.κ (n, n)
  injective p := R.injective ⟨p, p⟩
  range p := R.range ⟨p, p⟩
  act_one {m n} p l x := ((R.jets_one (u := (n - m, n - m)) ⟨sub_nonneg.2 l, sub_nonneg.2 l⟩).2 (v := (m, m)) (w := (n, n)) ⟨p, p⟩ (by simp) x).trans (one_smul ..)
  dense {m} p := bot_unique <| le_trans (Rk.anti_right <| Submodule.span_mono <| by
    rintro _ ⟨s, x, k, rfl⟩
    exact ⟨R.g s, S.Θ x, (R.poly s).mono ⟨s.mem.2, s.mem.2⟩, R.lies s, S.Θ_mem (s.low k), fun n z l h =>
      R.act_val s (w := (n, n)) ⟨p.trans l, p.trans l⟩ h (T.poly_mem ⟨sub_nonneg.2 l, sub_nonneg.2 l⟩ h) (by simp) k⟩) (R.dense (v := (m, m)) ⟨p, p⟩).le

theorem Trivial.Jets.standard {R : T.Trivial L} {y z} (j : R.Jets (D, D) (act L · · y) z) (m : y ∈ Y.wideSec (T.deg (D, D))) (o : Lies T.reservedᶜ y) : (R.standard h).Jets D y z :=
  ⟨m, o, j.poly, fun {n} l => j.2 (v := (n - D, n - D)) (w := (n, n)) ⟨sub_nonneg.2 l, sub_nonneg.2 l⟩ (by simp)⟩

theorem Trivial.jets_seq {s : _ → Y.Ring} (p : 0 ≤ u) (m : ∀ q, s q ∈ Y.all.sec (T.deg u)) (o : Lies T.reservedᶜ s) : ∃ z, R.Jets u (act L · · (Y.seq s)) z :=
  (R.exists_jets (.ofSeq M T m o) p).imp fun _ j => j.congr fun _ _ => LinearMap.ext (Endo.lim_ofSeq L m o (T.isConvex p) (map_add ..).symm)

theorem Trivial.jets_near {y : _ → Y.Fn} (p : 0 ≤ u) (m : mk₃ y ∈ Y.wideSec (T.deg u)) (c : T.Clear u fun q (_ : Unit) => y q) (o : Lies T.reservedᶜ y) :
    ∃ z, R.Jets u (act L · · (mk₃ y)) z := by
  obtain ⟨C⟩ := c.nonempty (fun q _ => o.apply q) T.free one_pos
  have sub := Set.union_subset (le_refl T.reservedᶜ) T.off_free.subset_compl_right
  have eq : Y.seq C.σ * mk₃ y = Y.seq (C.β · ()) := by
    rw [seq_apply, seq_apply, ← RingHom.map_mul, ← sub_eq_zero, ← RingHom.map_sub]
    exact null_mono C.null fun q => rkOf_le_of_dvd (A := Y.Fn) (C.dvd q ())
  obtain ⟨σ, a⟩ := R.jets_seq zero_le_one C.den (lies_pi.2 fun q => (C.lies q).1.mono sub)
  obtain ⟨β, b⟩ := R.jets_seq (add_nonneg p zero_le_one) (C.num · ()) (lies_pi.2 fun q => ((C.lies q).2.1.apply _).mono sub)
  have wide := Free.seq_mem C.den (T.isConvex zero_le_one)
  have inj {v} (z : 0 ≤ v) : Function.Injective (act L (T.deg v) (T.deg (v + 1)) (Y.seq C.σ)) := fun x y e => by
    obtain ⟨_, same, narrow, -⟩ := C.narrow.exists (T.deg v)
    rw [← same] at narrow
    have k (x) := (act_act L narrow (one_mem (T.mono (le_add_of_nonneg_right (zero_le_one' (ℝ × ℝ))))) x).trans (congrArg (act L _ _ · x) (one_mul _))
    refine (C.narrow.bijective L _).1 (R.injective z ?_)
    have l (x) := ((R.jets_one zero_le_one).2 z rfl x).trans (one_smul ..)
    exact (l _).symm.trans ((congrArg _ ((k x).trans (e.trans (k y).symm))).trans (l _))
  obtain ⟨σ, rfl⟩ : IsUnit σ := isUnit_iff_rank.2 <| (Laurent.rank_le_one _).antisymm <| le_of_tendsto (tendsto_shift 1 1) <| (eventually_gt_atTop 1).mono fun n l => by
    have z : (0 : ℝ × ℝ) ≤ (n - 1, n - 1) := ⟨sub_nonneg.2 l.le, sub_nonneg.2 l.le⟩
    have k := S.even (X := (⊤ : Submodule _ _).map (R.κ _ ∘ₗ PermutationTwist.map (K := Up Y.C) S.γ (act L (T.deg (n - 1, n - 1)) (T.deg ((n - 1, n - 1) + 1)) (Y.seq C.σ)))) (y := σ)
      (by rintro _ ⟨x, -, rfl⟩; exact (R.range (add_nonneg z zero_le_one)).le ⟨_, rfl⟩) (by rintro _ ⟨x, -, rfl⟩; exact ⟨_, (a.2 z rfl x).symm⟩)
    rw [Rk.map_bot, LinearMap.ker_eq_bot.2 (by exact (R.injective (add_nonneg z zero_le_one)).comp (inj z)), ← Rk.map_eq (R.injective z), Submodule.map_top, R.range z, Submodule.map_bot,
      S.Rk_upTo, area_diag z.1, show ((n - 1, n - 1) + 1 : ℝ × ℝ) = (n, n) by ext <;> simp, area_diag (by linarith), ENNReal.ofReal_le_ofReal_iff (by positivity)] at k
    rwa [one_mul, div_le_iff₀ (by positivity)]
  refine ⟨σ⁻¹.1 * β, p, fun v w z e x => ?_⟩
  rw [mul_smul, ← b.2 z (w := w + 1) (by rw [← e, add_assoc]), ← eq]
  exact eq_inv_smul_iff (g := σ) |>.2 <| (a.2 (e ▸ add_nonneg z p) rfl _).symm.trans (congrArg _ (act_act L (by simpa [← e] using m) (by simpa using! wide) x))

end FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair
