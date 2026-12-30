import Gln.GaussianModel.FormsAsCovers.FibrePowers.BaseChange.Main

noncomputable section
namespace FormsAsCovers.Summit
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Filter Topology
open Grand.Volume (tail)
open scoped Pointwise Grand.Volume

variable (K F K' F' : Type) [OpField K] [OpField F] [Consts K F] [OpField K'] [OpField F'] [Consts K' F']

structure Change where
  j : K →ₒ K'
  hom : F →ₒ F'
  const (a : K) : hom (emb K F a) = emb K' F' (j a)
  shadow (a : K') (s : Finset F) : ∀ ε > 0, ∃ b : K, ‖a‖ ≤ ‖b‖ + ε ∧ ∀ x ∈ s, ‖x * emb K F b‖ ≤ ‖hom x * emb K' F' a‖ + ε

variable {K F K' F'} {K'' F'' I : Type} [OpField K''] [OpField F''] [Consts K'' F''] [Countable I]

namespace Change

@[simps] def ofOnto (j : K →ₒ K') (hom : F →ₒ F') (const : ∀ a, hom (emb K F a) = emb K' F' (j a)) (onto : Function.Surjective j) : Change K F K' F' :=
  ⟨j, hom, const, onto.forall.2 fun b _ _ p => ⟨b, by simp [p.le], fun _ _ => by simp [← const, ← map_mul, p.le]⟩⟩

abbrev same [Consts K F'] (hom : F →ₒ F') (const : ∀ a, hom (emb K F a) = emb K F' a) : Change K F K F' := ofOnto (.id K) hom const fun a => ⟨a, rfl⟩

variable (K F) in
protected abbrev id : Change K F K F := same (.id F) fun _ => rfl

@[simps] def trans (c : Change K F K' F') (e : Change K' F' K'' F'') : Change K F K'' F'' :=
  ⟨e.j.comp c.j, e.hom.comp c.hom, by simp [c.const, e.const], fun a s ε p => by
    obtain ⟨b, l, h⟩ := e.shadow a (s.image c.hom) _ (half_pos p)
    obtain ⟨b', l', h'⟩ := c.shadow b s _ (half_pos p)
    exact ⟨b', by linarith, fun x m => by rw [OpHom.comp_apply]; linarith [h' x m, h _ (Finset.mem_image_of_mem _ m)]⟩⟩

variable (K F) in
@[simps] def ultra (U : Ultrafilter I) : Change K F (UltraPower K U) (UltraPower F U) := ⟨UltraPower.diag U, UltraPower.diag U, fun a => (emb_mk fun _ => a).symm,
  (UltraPower.mk_surjective U).forall.2 fun a s ε p => by
    obtain ⟨i, l, h⟩ := (((UltraPower.tendsto_rank U a).eventually_const_le (sub_lt_self _ p)).and (s.eventually_all.2 fun x _ =>
      (UltraPower.tendsto_rank U ((fun _ => x) * fun i => emb K F (a i))).eventually_le_const (lt_add_of_pos_right _ p))).exists
    exact ⟨a i, by linarith, fun x m => (h x m).trans_eq (by rw [emb_mk, map_mul]; rfl)⟩⟩

variable (c : Change K F K' F') {Λ : ℝ}

theorem excess_image (S T : Set F) : excess K' Λ (c.hom '' S) (c.hom '' T) ≤ excess K Λ S T := excess_image_le c.j.toRingHom c.hom.toRingHom c.const S T

theorem excess_single (z : F) (pos : 0 < Λ) : excess K Λ {z} ∅ ≤ excess K' Λ {c.hom z} ∅ := le_excess fun y r r0 l => le_of_forall_pos_le_add fun η e0 => by
  obtain ⟨ε, p, tiny⟩ := exists_pos_mul_lt e0 (2 + Λ)
  rw [Submodule.span_empty, bot_sup_eq] at l
  obtain ⟨a, small, w, dvd⟩ := exists_of_Rk_lt (r := Λ * (r + ε)) (l.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by gcongr; simpa)))
  obtain ⟨b, rank, le⟩ := c.shadow (1 - a) {z} _ (mul_pos pos p)
  replace le := le z (by simp)
  rw [map_sub, map_one, mul_one_sub, show c.hom z - c.hom z * emb K' F' a = _ from dvd] at le
  obtain ⟨v, reg⟩ := OpField.regular b
  have : excess K Λ {z} ∅ ≤ r + 2 * ε + ‖z * emb K F b‖ := excess_le (by positivity) <|
    (Rk_span_le_norm (a := 1 - b * v) (Submodule.mem_sup_right (by simp [mul_sub, ← mul_assoc]))).trans <| ENNReal.ofReal_le_ofReal <| by
      linarith [rank_one_sub (e := b * v) (by rw [← mul_assoc, reg]), reg ▸ rank_mul_le_left (b * v) b, norm_sub_norm_le 1 a, norm_one (α := K')]
  linarith [rank_mul_le_left y w]

protected theorem excess [Serves K F] (V : Set F) (f : V.Finite) : ∀ Λ > 0, excess K' Λ (c.hom '' V) ∅ = excess K Λ V ∅ := fun Λ pos => by
  refine le_antisymm (by simpa using c.excess_image V ∅) ?_
  lift V to Finset F using f
  obtain ⟨b, z, n, a, m, le⟩ := Powers.exists_spanning (K := K) V
  refine le_of_mul_le_mul_left ?_ n
  calc ‖b‖ * tail K Λ V ≤ _ := by simpa using Volume.le_tail_smul (K := K) pos a.symm
    _ ≤ _ := (le Λ).trans (c.excess_single z pos)
    _ ≤ tail K' Λ (emb K' F' (c.j b) • V.image c.hom) := excess_le_of_span (by
      simpa [← image_smul, image_image, c.const] using map_mem_span c.j.toRingHom c.hom.toRingHom.toAddMonoidHom (by simp [c.const]) m) (empty_subset _)
    _ ≤ _ := by
      simpa [tail] using Volume.tail_const_le (S := V.image c.hom) (e := c.j b) pos (Finset.forall_mem_image.2 fun s m t n => by
        rw [Finset.mem_singleton.1 n, ← c.const]; exact Powers.apart_map c.hom (a s m _ (by simp)))

end Change

variable [HasPoints K F]

variable (F) in
theorem exists_change (j : K →ₒ K') : ∃ (G : Type) (_ : OpField G) (_ : Consts K' G) (_ : HasPoints K' G) (c : Change K F K' G), c.j = j := by
  obtain ⟨G, _, _, i, ⟨pts, I, U, p, h, old⟩, const, -⟩ := Powers.exists_extension' F j
  obtain ⟨φ, rep, e⟩ := h.exists_hom (.id K')
  refine ⟨G, _, _, pts, ⟨j, i, const, fun a s ε pos => ?_⟩, rfl⟩
  obtain ⟨T, -, t, lies⟩ := (lies_pi.2 fun x : s => h.lies (i x)).exists_countable
  obtain ⟨b, rank, le⟩ := Powers.exists_shadow j a t
  refine ⟨b, by linarith, fun x m => le_add_of_le_of_nonneg ?_ pos.le⟩
  rw [← i.rank_map, ← φ.rank_map, ← φ.rank_map (_ * _)]
  simp only [map_mul, const, e]
  refine le_of_tendsto_of_tendsto' ((rep _).mul (.const _)).tendsto ((rep _).mul (.const _)).tendsto fun ω => ?_
  obtain ⟨y, k⟩ := old ω x
  simpa [← k, ← map_mul] using le y (j.lies_iff.1 (k ▸ (lies.apply ⟨x, m⟩).apply ω))

instance instHasPointsUltraPower (U : Ultrafilter I) : HasPoints (UltraPower K U) (UltraPower F U) := by
  obtain ⟨Ω, V, p, h⟩ := HasPoints.points (K := K) (F := F)
  obtain ⟨φ, rep, const⟩ := h.exists_hom (.id K)
  choose r e using UltraPower.mk_surjective (F := F) U
  let box : Filter (I → Ω) := ⟨{S | ∃ A : I → Set Ω, (∀ i, A i ∈ V) ∧ ∀ ω, (∀ i, ω i ∈ A i) → ω ∈ S}, ⟨_, fun _ => univ_mem, fun _ _ => trivial⟩,
    fun ⟨A, a, b⟩ l => ⟨A, a, fun ω m => l (b ω m)⟩,
    fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, fun i => inter_mem (a i) (c i), fun ω m => ⟨b ω (m · |>.1), d ω (m · |>.2)⟩⟩⟩
  have : box.NeBot := forall_mem_nonempty_iff_neBot.1 fun S ⟨A, a, b⟩ => ⟨_, b _ fun i => (V.nonempty_of_mem (a i)).choose_spec⟩
  have null {f : I → Ω → K} {z : I → F} (k : ∀ i, Rep (f i) (φ (z i))) (e : UltraPower.mk U z = 0) :
      Tendsto (fun ω : I → Ω => UltraPower.mk U fun i => f i (ω i)) (Ultrafilter.of box) (𝓝 0) := NormedAddGroup.tendsto_nhds_zero.2 fun ε q =>
    Ultrafilter.of_le box ⟨_, fun i => (k i).tendsto.eventually_le_const (lt_add_of_pos_right _ (half_pos q)), fun ω m =>
      (le_of_tendsto_of_tendsto' (UltraPower.tendsto_rank ..) ((UltraPower.tendsto_rank U z).add_const (ε / 2)) (by simpa using m)).trans_lt (by simpa [e])⟩
  refine ⟨_, .of box, fun ω s => UltraPower.mk U fun i => p (ω i) (r s i), (UltraPower.mk_surjective U).forall.2 fun a => ?_, fun s t => ?_, fun s t => ?_,
    fun g s => ?_, fun s => (lies_pi.2 fun i => h.lies (r s i)).of fun g k => funext fun ω => ?_⟩
  · simpa only [← map_sub] using! null (z := r (emb _ _ (UltraPower.mk U a)) - fun i => emb K F (a i))
      (fun i => by rw [Pi.sub_apply, map_sub, const]; exact (rep _).sub (.const _)) (by simp [e, emb_mk])
  · simpa only [← map_sub, ← map_add] using! null (z := r (s + t) - (r s + r t))
      (fun i => by dsimp; rw [map_sub, map_add]; exact (rep _).sub ((rep _).add (rep _))) (by simp [e])
  · simpa only [← map_sub, ← map_mul] using! null (z := r (s * t) - r s * r t)
      (fun i => by dsimp; rw [map_sub, map_mul]; exact (rep _).sub ((rep _).mul (rep _))) (by simp [e])
  · simpa only [← map_sub, UltraPower.smul_mk] using! null (z := r (g • s) - g • r s)
      (fun i => by dsimp; rw [map_sub, map_smul]; exact (rep _).sub ((rep _).smul g)) (by rw [map_sub, Pi.smul_def, ← UltraPower.smul_mk, e, e, sub_self])
  · exact (UltraPower.smul_mk ..).trans (congrArg _ (funext fun i => congrFun₂ k i (ω i)))

end FormsAsCovers.Summit
