import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.TameLocalMatrices

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Matrix

local notation "I" => ℕ × ℕ × ℕ

variable {K F α : Type} [OpField K] [OpField F] [Consts K F] [Fintype α] {B : Ground}

theorem tendsto_depth (m) (a : I → B.E) : Tendsto (B.depth m <| a ·) tripleUltrafilter (𝓝 (B.rank tripleUltrafilter m a)) :=
  let ⟨x, _, t⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds' (tripleUltrafilter.map (B.depth m <| a ·))
    (univ_mem' (f := tripleUltrafilter.1) fun _ => (B.depth_mem ..).imp_right (·.trans (Laurent.rank_le_one _)))
  tendsto_nhds_limUnder ⟨x, t⟩

theorem rank_le_one' (m) (a : I → B.E) : B.rank tripleUltrafilter m a ≤ 1 := le_of_tendsto' (tendsto_depth m a) fun _ => (B.depth_mem ..).2.trans (Laurent.rank_le_one _)

variable (K) in
theorem exists_fold [DecidableEq α] [Nonempty α] (x : Matrix α α F) : ∃ (S : Matrix α α K) (w : α × α → K), S.map (emb K F) * S.map (emb K F) = 1 ∧
    S.map (emb K F) * x * S.map (emb K F) = diagonal fun _ => ∑ p, x p.1 p.2 * emb K F (w p) := by
  obtain ⟨_, P, -, -, tot, -, off⟩ := Mx.exists_full (k := K) (ι := α) x
  have comm {c : K} : c ⫫ x → ∀ i j, Commute (emb K F c) (x i j) := fun ⟨T, a, b⟩ i j => Apart.commute ⟨T, (emb K F).lies_iff.2 a, (b.apply i).apply j⟩
  have e : P.swap.map (emb K F) = (P.map (emb K F)).swap := Matrix.ext fun i j => map_mul (emb K F) (P.inj j) (P.proj i)
  replace tot : ∑ i, (P.map (emb K F)).inj i * (P.map (emb K F)).proj i = 1 := by simpa using! congrArg (emb K F) tot
  refine ⟨P.swap, fun p => P.inj p.1 * P.proj p.2, e ▸ Mx.Packing.Full.swap_swap tot, ?_⟩
  rw [e, Mx.Packing.swap_conj (P.map (emb K F)) (fun _ _ _ => ⟨comm (off _).1 .., comm (off _).2 ..⟩), Fintype.sum_prod_type]
  simp only [map_mul, ← mul_assoc, ← (comm (off _).1 _ _).eq]; rfl

theorem rk_folded [DecidableEq α] {S : Type} [Ring S] (ρ : S →+* F) {V Z : Matrix α α S} {y} (sq : V * V = 1) (e : V * Z * V = diagonal fun _ => y) :
    Mx.rk (Z.map ρ) = Fintype.card α * ‖ρ y‖ := by
  have le (Z : Matrix α α S) : Mx.rk ((V * Z * V).map ρ) ≤ Mx.rk (Z.map ρ) := by rw [Matrix.map_mul, Matrix.map_mul]; exact (Mx.rk_mul_le_left ..).trans (Mx.rk_mul_le_right ..)
  have k := le (V * Z * V)
  rw [show V * (V * Z * V) * V = V * V * Z * (V * V) by simp only [mul_assoc], sq, one_mul, _root_.mul_one] at k
  rw [k.antisymm (le Z), e, diagonal_map ρ.map_zero, Mx.rk_diagonal]; simp

def limHom (φ : F →+* B.E) : Up F →+* UltraPower B.E tripleUltrafilter :=
  (mk₃ : (I → F) →+* Up F).liftOfSurjective mk₃_surjective ⟨(UltraPower.mk tripleUltrafilter).comp (φ.compLeft I), fun a m =>
    norm_eq_zero.1 (tendsto_nhds_unique (UltraPower.tendsto_rank tripleUltrafilter (φ <| a ·)) ((mk₃_eq_zero.1 m).congr fun _ => (norm_hom φ _).symm))⟩

theorem limHom_mk (φ : F →+* B.E) (a) : limHom φ (mk₃ a) = UltraPower.mk tripleUltrafilter (φ <| a ·) := RingHom.liftOfSurjective_comp_apply ..

variable (K) in
structure IsBezout (φ : F →+* B.E) : Prop where
  const (c : K) : φ (emb K F c) ∈ B.ring
  out (x : F) : ∃ c : K, ∃ u ∈ B.ring, ‖c‖ ≤ ‖x‖ ∧ φ (x * emb K F c) * u = φ x

namespace IsBezout
variable {φ : F →+* B.E} (h : IsBezout K φ)

variable (φ) in
def ring : Subring (Up F) := ((B.seqs I).map (UltraPower.mk tripleUltrafilter)).comap (limHom φ)

theorem mk_mem {a : I → F} (m : ∀ q, φ (a q) ∈ B.ring) : mk₃ a ∈ ring φ := ⟨_, B.mem_seqs.2 m, (limHom_mk ..).symm⟩

include h

theorem const_mem (c : Up K) : emb _ (Up F) c ∈ ring φ := by rw [← mk_rep c, emb_mk₃]; exact mk_mem fun _ => h.const _

theorem single (x : Up F) : ∃ c : Up K, ∃ u ∈ ring φ, ‖c‖ ≤ ‖x‖ ∧ x * emb _ _ c * u = x := by
  obtain ⟨c, u, m, l, e⟩ : ∃ c : Up K, ∃ u ∈ (B.seqs I).map (UltraPower.mk tripleUltrafilter), ‖c‖ ≤ ‖x‖ ∧ limHom φ (x * emb _ _ c) * u = limHom φ x := by
    obtain ⟨x, rfl⟩ := mk₃_surjective x
    choose c u m l e using fun q => h.out (x q)
    exact ⟨mk₃ c, _, ⟨u, B.mem_seqs.2 m, rfl⟩, le_of_tendsto_of_tendsto' (tendsto_mk₃ c) (tendsto_mk₃ x) l, by
      rw [emb_mk₃, ← RingHom.map_mul, limHom_mk, limHom_mk, ← map_mul]; exact congrArg _ (funext e)⟩
  obtain ⟨⟨y, a⟩, d, b⟩ := And.intro (OpField.regular (x * emb _ _ c)) (OpField.regular c)
  have inv : emb _ (Up F) c * (1 - y * (x * emb _ _ c)) = 0 := norm_le_zero_iff.1 <| by
    have k := norm_frobenius x (emb _ _ c) (1 - y * (x * emb _ _ c))
    have le := (congrArg norm e).ge.trans (Laurent.rank_mul_le_left ..)
    rw [mul_one_sub (x * _), ← mul_assoc (x * _), a, sub_self, norm_zero, OpHom.rank_map] at k; rw [norm_hom, norm_hom] at le; linarith
  rw [mul_one_sub, sub_eq_zero] at inv
  refine ⟨c, emb _ _ d * emb _ _ c * y * x, ?_, l, (AddMonoidHomClass.isometry_of_norm _ (norm_hom (limHom φ))).injective ?_⟩
  · rw [ring, Subring.mem_comap, RingHom.map_mul, ← e, ← mul_assoc, ← RingHom.map_mul, mul_assoc _ y, mul_assoc, ← inv]
    exact mul_mem (show _ ∈ ring φ from mul_mem (h.const_mem d) (h.const_mem c)) m
  · rw [mul_assoc _ y, ← mul_assoc (x * _), mul_assoc x, ← map_mul, ← map_mul, ← mul_assoc c, b, ← mul_assoc, RingHom.map_mul, ← e, ← mul_assoc, ← RingHom.map_mul, a]

variable [Serves K F]

def order : Order K F where
  ring := ring φ
  const := h.const_mem
  smul g x m := by
    obtain ⟨_, ⟨θ, rfl⟩, -, e⟩ := Serves.out (K := Up K) g ∅ (fun _ => x) Set.countable_empty nofun
    have := mul_mem (mul_mem (h.const_mem θ) m) (h.const_mem θ⁻¹.1)
    rwa [show emb _ _ θ.1 * x = _ * emb _ _ θ.1 from e 0, mul_assoc, ← map_mul, θ.mul_inv, map_one, _root_.mul_one] at this
  along {x} m := by
    obtain ⟨u, k⟩ := (m.mono fun _ ⟨u, m, e⟩ => (⟨⟨u, m⟩, e⟩ : ∃ u : B.seqs I, UltraPower.mk tripleUltrafilter u.1 = _)).choice
    filter_upwards [slow_le (r := 0) (fun l => UltraPower.tendsto_rank tripleUltrafilter ((u l).1 - (φ <| rep (x l) ·))) (k.mono fun l e => by
      rw [map_sub, ← limHom_mk, mk_rep, e, sub_self, norm_zero])] with ℓ k
    refine ⟨fun q => (u (ℓ q)).1 q, B.mem_seqs.2 fun q => B.mem_seqs.1 (u _).2 q, ?_⟩
    rw [along, limHom_mk, ← sub_eq_zero, ← map_sub, ← norm_le_zero_iff]; exact k _ (UltraPower.tendsto_rank ..)
  bezout {α β} _ _ x := by
    classical
    cases isEmpty_or_nonempty β
    · exact ⟨0, 0, isEmptyElim, Mx.rk_zero.trans_le (Mx.rk_nonneg _), Subsingleton.elim ..⟩
    obtain ⟨y, reg, -⟩ := Mx.regular x
    obtain ⟨S, w, sq, e⟩ := exists_fold (Up K) (y * x)
    generalize ∑ p, (y * x) p.1 p.2 * emb _ (Up F) (w p) = z at e
    obtain ⟨c, u, m, l, eq⟩ := h.single z
    refine ⟨S * diagonal fun _ => c, diagonal (fun _ => u) * S.map (emb _ (Up F)), fun a b => by rw [diagonal_mul]; exact mul_mem m (h.const_mem _), ?_, ?_⟩
    · refine (Mx.rk_mul_le_right ..).trans (le_trans ?_ ((congrArg Mx.rk e).ge.trans ((Mx.rk_mul_le_left ..).trans ((Mx.rk_mul_le_right ..).trans (Mx.rk_mul_le_right ..)))))
      rw [Mx.rk_diagonal, Mx.rk_diagonal]; exact Finset.sum_le_sum fun _ _ => l
    rw [Matrix.map_mul, diagonal_map (map_zero _)]
    generalize S.map (emb (Up K) (Up F)) = W at sq e
    have k : W * (y * x) * W * diagonal (fun _ => emb (Up K) (Up F) c) * diagonal (fun _ => u) = W * (y * x) * W := by rw [e, diagonal_mul_diagonal, diagonal_mul_diagonal, eq]
    replace k := congrArg (fun t : Matrix β β (Up F) => x * W * t * W) k
    simpa only [← Matrix.mul_assoc, reg, show x * W * W = x by rw [Matrix.mul_assoc, sq, Matrix.mul_one]] using k

set_option maxHeartbeats 400000 in
def link {S : Twin K F} {A : B.Tame tripleUltrafilter} (splits : B.SplitsAt tripleUltrafilter) (const : ∀ c : Up K, limHom φ (emb _ _ c) ∈ Set.range A.ι)
    (sample : ∀ {v z}, S.IsSample v z → z ∈ ring φ ∧ limHom φ z ∈ Set.range A.ι)
    (narrow : ∀ ε > 0, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z, S.IsSample (t, t) z → ∃ a : B.seqs I, limHom φ z = UltraPower.mk tripleUltrafilter a.1 ∧ ∀ m, ‖z‖ ≤ B.rank tripleUltrafilter m a + ε) : Link A S :=
  have loc {x} : x ∈ ring φ → B.IsLocal (limHom φ x) := fun ⟨a, m, e⟩ => e ▸ splits.isLocal ⟨a, m⟩
  ⟨limHom φ, norm_hom _, splits, h.order, loc, fun s => (sample s).imp_left loc, const, fun c k ε p => by
    obtain ⟨r, below⟩ := c.below
    obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt p ((k + 1) * |r|)
    filter_upwards [narrow δ pos, Ioc_mem_nhdsGT pos] with t narrow le m z all large
    obtain rfl | _ := eq_zero_or_neZero k
    · exact le_trans (by simpa using p.le) (Mx.rk_nonneg _)
    obtain ⟨W, w, sq, e⟩ := exists_fold (Up K) z
    have s := Pads.IsSample.comb (fun p : Fin k × Fin k => all p.1 p.2) w
    generalize ∑ p, z p.1 p.2 * emb _ (Up F) (w p) = y at e s
    obtain ⟨a, eq, deep⟩ := narrow y s
    let ρ := (splits.loc c m).comp ((limHom φ).restrict (ring φ) splits.ring fun _ => loc)
    let Z : Matrix (Fin k) (Fin k) (ring φ) := .of fun i j => ⟨_, (sample (all i j)).1⟩
    let V : Matrix (Fin k) (Fin k) (ring φ) := .of fun i j => ⟨_, h.const_mem (W i j)⟩
    have x : V * Z * V = diagonal fun _ => ⟨y, (sample s).1⟩ := Matrix.map_injective (ring φ).subtype_injective <| by
      beta_reduce; rw [Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero _)]; exact e
    replace sq : V * V = 1 := Matrix.map_injective (ring φ).subtype_injective <| by beta_reduce; rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]; exact sq
    replace large : k - t ≤ k * ‖y‖ := large.trans ((rk_folded (ring φ).subtype sq x).trans (by simp)).le
    refine le_trans ?_ ((rk_folded ρ sq x).trans (congrArg (_ * ‖·‖) ((congrArg (c.loc m) eq).trans (splits.loc_mk a)))).ge
    rw [Fintype.card_fin]
    have b := (below m a).2.trans (mul_le_mul (le_abs_self r) (sub_le_sub_left (sub_le_iff_le_add.2 (deep m)) 1) (sub_nonneg.2 (rank_le_one' m a.1)) (abs_nonneg r))
    linarith only [small, mul_le_mul_of_nonneg_left b k.cast_nonneg, mul_le_mul_of_nonneg_left large (abs_nonneg r), mul_le_mul_of_nonneg_left le.2 (abs_nonneg r)]⟩

end FormsAsCovers.Summit.Prime.Yoneda.IsBezout
