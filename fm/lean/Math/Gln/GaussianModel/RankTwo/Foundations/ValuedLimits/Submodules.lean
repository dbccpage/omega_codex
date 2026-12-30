import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Extension
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.ArtinReesKrull

noncomputable section
namespace RankTwoForms.ValuedProd
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField
open IsScalingEmbedding (lat_map_snd)

variable {I ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)]
  {θ : I → ℝ} {s : ℝ} (V : ValuedProd 𝒰 K θ)

def limMod (M : ∀ i, (K i).Mod ι) : V.K.Mod ι := (lat (V.lim fun i => (exists_image (M i)).choose)).map .snd

@[simp] theorem limMod_le_ball (M : ∀ i, (K i).Mod ι) : V.limMod M ≤ ball 0 := map_le_ball _ (lat_le_ball _)

theorem exists_lat_map (M : ∀ i, (K i).Mod ι) :
    ∃ X : ∀ i, (K i).Sub (ι ⊕ ι), (∀ i, M i ⊓ ball 0 = (lat (X i)).map .snd) ∧ V.limMod M = (lat (V.lim X)).map .snd :=
  ⟨_, fun i => by rw [lat_map_snd, (exists_image (M i)).choose_spec], rfl⟩

private theorem le_of_lens {L : Lin} [Tensor L] [ValuedField L] {Y Z : L.Mod ι} (l : Y ≤ ball 0) (h : ∀ᶠ s in atTop, len Y (Z ⊔ ball s) ≤ 0) : Y ≤ Z :=
  le_of_forall_le_sup_ball fun t => let ⟨s, h, q⟩ := (h.and (eventually_ge_atTop t)).exists; (le_of_len (by within) h).trans (by gcongr)

variable [Countable I] (p : ∀ᶠ i in 𝒰, 0 < θ i) (M N : ∀ i, (K i).Mod ι)
include p

theorem tendsto_len_limMod (q : 0 < s := by positivity) :
    Tendsto (fun i => len (M i ⊓ ball 0) (N i ⊔ ball (s * θ i)) / θ i) 𝒰 (𝓝 (len (V.limMod M) (V.limMod N ⊔ ball s))) := by
  obtain ⟨X, x, a⟩ := V.exists_lat_map M
  obtain ⟨Y, y, b⟩ := V.exists_lat_map N
  rw [a, b]
  refine (V.tendsto_len p X Y .snd .snd q).congr' (p.mono fun i p => ?_)
  dsimp only
  rw [← x, ← y, sup_comm, ← sup_inf_assoc_of_le _ (ball_le_ball (by positivity)), len_inf_of_le inf_le_right, sup_comm]

theorem tendsto_rkMod (q : 0 < s := by positivity) : Tendsto (fun i => rkMod (s * θ i) (M i)) 𝒰 (𝓝 (rkMod s (V.limMod M))) := by
  obtain ⟨X, x, a⟩ := V.exists_lat_map M
  simpa only [test_eq_rkMod, ← x, ← a, rkMod_inf_ball] using V.tendsto_test_lim .snd X q

variable {M N}

theorem limMod_le_iff : V.limMod M ≤ V.limMod N ↔ ∀ s > 0, Tendsto (fun i => len (M i ⊓ ball 0) (N i ⊔ ball (s * θ i)) / θ i) 𝒰 (𝓝 0) :=
  ⟨fun l s q => by simpa only [len_of_le (l.trans le_sup_left)] using V.tendsto_len_limMod p M N q, fun h => le_of_lens (by simp) <|
    (eventually_gt_atTop 0).mono fun s q => (tendsto_nhds_unique (V.tendsto_len_limMod p M N q) (h s q)).le⟩

theorem limMod_mono (h : ∀ᶠ i in 𝒰, M i ⊓ ball 0 ≤ N i) : V.limMod M ≤ V.limMod N :=
  (V.limMod_le_iff p).2 fun _ _ => tendsto_const_nhds.congr' (h.mono fun i h => by simp [len_of_le (h.trans le_sup_left)])

theorem limMod_congr (h : ∀ᶠ i in 𝒰, M i ⊓ ball 0 = N i ⊓ ball 0) : V.limMod M = V.limMod N :=
  (V.limMod_mono p (h.mono fun _ h => h.le.trans inf_le_left)).antisymm (V.limMod_mono p (h.mono fun _ h => h.ge.trans inf_le_left))

theorem map_lat_lim_le {X : ∀ i, (K i).Sub κ} {Y : ∀ i, (K i).Sub μ} {f : Mat κ ι} {g} (h : ∀ᶠ i in 𝒰, (lat (X i)).map f ≤ (lat (Y i)).map g) :
    (lat (V.lim X)).map f ≤ (lat (V.lim Y)).map g := le_of_lens (map_le_ball _ (lat_le_ball _)) <| (eventually_gt_atTop 0).mono fun _ q =>
  le_of_tendsto (V.tendsto_len p X Y f g q) (h.mono fun i h => by simp [len_of_le (h.trans le_sup_left)])

theorem limMod_eq {X : ∀ i, (K i).Sub κ} {f : Mat κ ι} (h : ∀ᶠ i in 𝒰, M i ⊓ ball 0 = (lat (X i)).map f) : V.limMod M = (lat (V.lim X)).map f := by
  obtain ⟨Y, y, e⟩ := V.exists_lat_map M
  simp only [y] at h
  exact e.trans ((V.map_lat_lim_le p (h.mono fun _ => Eq.le)).antisymm (V.map_lat_lim_le p (h.mono fun _ => Eq.ge)))

theorem limMod_sub (X : ∀ i, (K i).Sub ι) : V.limMod (fun i => sub (X i)) = lat (V.lim X) := by
  simpa using V.limMod_eq p (M := fun i => sub (X i)) (X := X) (f := 1) (by simp [lat])

theorem limMod_lat (X : ∀ i, (K i).Sub ι) : V.limMod (fun i => lat (X i)) = lat (V.lim X) :=
  (V.limMod_congr p (by simp [lat])).trans (V.limMod_sub p X)

theorem limMod_bot : V.limMod (fun i => (⊥ : (K i).Mod ι)) = ⊥ := by simpa using V.limMod_lat p fun _ => (⊥ : Lin.Sub _ ι)

theorem exists_limMod {Y : V.K.Mod ι} (l : Y ≤ ball 0) : ∃ M, (∀ i, M i ≤ ball 0) ∧ V.limMod M = Y := by
  obtain ⟨R, rfl⟩ := exists_image Y
  obtain ⟨X, -, rfl⟩ := V.exists_lim R
  have b (i) := map_le_ball .snd (lat_le_ball (X i))
  exact ⟨_, b, by rw [V.limMod_eq p (.of_forall fun i => inf_eq_left.2 (b i)), lat_map_snd, inf_eq_left.2 l]⟩

theorem limMod_map (f : Mat ι κ) (l : ∀ᶠ i in 𝒰, M i ≤ ball 0) : V.limMod (fun i => (M i).map f) = (V.limMod M).map f := by
  obtain ⟨X, x, a⟩ := V.exists_lat_map M
  rw [a, Lin.Sub.map_map]
  exact V.limMod_eq p (l.mono fun i l => by rw [← Lin.Sub.map_map, ← x, inf_eq_left.2 l, inf_eq_left.2 (map_le_ball f l)])

variable (M) in
theorem limMod_prod (N : ∀ i, (K i).Mod κ) : V.limMod (fun i => (M i).prod (N i)) = (V.limMod M).prod (V.limMod N) := by
  obtain ⟨X, x, a⟩ := V.exists_lat_map M
  obtain ⟨Y, y, b⟩ := V.exists_lat_map N
  have e (L : Lin) (X : L.Sub (ι ⊕ ι)) (Y : L.Sub (κ ⊕ κ)) : (X.prod Y).map (.prod .snd .snd) = (X.map .snd).prod (Y.map .snd) := by
    refine le_antisymm (map_le_iff.2 fun x m => ?_) fun x m => ?_
    · rw [Lin.Sub.mem_prod] at m
      exact Lin.Sub.mem_prod.2 ⟨Lin.Sub.mem_map.2 ⟨_, m.1, by simp⟩, Lin.Sub.mem_map.2 ⟨_, m.2, by simp⟩⟩
    · rw [Lin.Sub.mem_prod, mem_map_snd, mem_map_snd] at m
      obtain ⟨⟨u, a⟩, v, b⟩ := m
      exact Lin.Sub.mem_map.2 ⟨_, rel_prod.2 ⟨a, b⟩, by ext (_ | _) <;> simp⟩
  rw [a, b, ← e, ← lat_prod, ← V.lim_prod]
  refine V.limMod_eq p (.of_forall fun i => ?_)
  rw [lat_prod, e, ← x, ← y, ← ball_prod]; ext; simp only [Lin.Sub.mem_inf, Lin.Sub.mem_prod]; tauto

theorem limMod_sup (m : ∀ᶠ i in 𝒰, M i ≤ ball 0) (n : ∀ᶠ i in 𝒰, N i ≤ ball 0) : V.limMod (fun i => M i ⊔ N i) = V.limMod M ⊔ V.limMod N := by
  simp only [Lin.Sub.sup_eq_map]
  rw [V.limMod_map p _ (by filter_upwards [m, n] with i m n; rw [← ball_prod]; gcongr), V.limMod_prod p]

variable (M) in
theorem limMod_move (g) : V.limMod (fun i => move g (M i)) = move g (V.limMod M) := by
  obtain ⟨X, x, a⟩ := V.exists_lat_map M
  rw [a, Hom.map_map, move_lat, ← V.lim_perm]
  exact V.limMod_eq p (.of_forall fun i => by simpa using congrArg (move g ·) (x i))

theorem lies_limMod {S} (h : ∀ i, Lies S (M i)) : Lies S (V.limMod M) := by
  choose T l c e using h
  refine ⟨⋃ i, T i, Set.iUnion_subset l, Set.countable_iUnion c, fun g f => ?_⟩
  simp only [← V.limMod_move p, fun i => e i g fun s m => f s (Set.mem_iUnion_of_mem i m)]

theorem limMod_ball (q : 0 ≤ s := by positivity) : V.limMod (fun i => (ball (s * θ i) : (K i).Mod ι)) = ball s := by
  obtain rfl | q := q.eq_or_lt
  · simpa using V.limMod_lat p fun _ => (⊤ : Lin.Sub _ ι)
  have b := V.limMod_le_ball fun i => (ball (s * θ i) : (K i).Mod ι)
  have k {t} (l : s ≤ t) : len (V.limMod fun i => (ball (s * θ i) : (K i).Mod ι)) (ball t) = (t - s) * Nat.card ι := by
    have h := V.tendsto_len_limMod p (fun i => (ball (s * θ i) : (K i).Mod ι)) (fun _ => ⊥) (q.trans_le l)
    simp only [V.limMod_bot p, bot_sup_eq] at h
    refine tendsto_nhds_unique h (tendsto_const_nhds.congr' (p.mono fun i p => ?_))
    dsimp only
    rw [inf_eq_left.2 (ball_le_ball (by positivity)), len_ball_ball (by gcongr)]; field_simp
  have l := le_of_len (within_ball b s) (by simp [k le_rfl])
  have e := len_eq_of_le_left l (ball (s + s))
  rw [k (by linarith), len_ball_ball (by linarith)] at e
  exact l.antisymm (nakayama (le_of_len (by within) (by rw [twist_ball]; linarith)) q)

theorem limMod_inf (h : ∀ᶠ i in 𝒰, ball (s * θ i) ≤ N i) : V.limMod (fun i => M i ⊓ N i) = V.limMod M ⊓ V.limMod N := by
  have n : V.limMod (fun i => M i ⊓ N i) ≤ V.limMod N := V.limMod_mono p (.of_forall fun _ => inf_le_left.trans inf_le_right)
  have b := V.limMod_le_ball M
  refine (le_inf (V.limMod_mono p (.of_forall fun _ => inf_le_left.trans inf_le_left)) n).antisymm (le_of_lens (inf_le_left.trans b) ?_)
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop s] with t q l
  have h : ∀ᶠ i in 𝒰, ball (t * θ i) ≤ N i := by filter_upwards [h, p] with i h p using le_trans (by gcongr) h
  have c : ball t ≤ V.limMod N := (V.limMod_ball p q.le).ge.trans (V.limMod_mono p (h.mono fun _ => inf_le_left.trans))
  have e := tendsto_nhds_unique (V.tendsto_len_limMod p M N q) <| (V.tendsto_len_limMod p M (fun i => M i ⊓ N i) q).congr' <| h.mono fun i h =>
    congrArg (· / θ i) (len_congr_right (by rw [sup_eq_left.2 h]; order))
  rw [sup_eq_left.2 c, len_eq_of_le_right _ (sup_le n c)] at e
  linarith

theorem limMod_comap (f : Mat κ ι) (h : ∀ᶠ i in 𝒰, ball (s * θ i) ≤ N i) : V.limMod (fun i => (N i).comap f) = (V.limMod N).comap f ⊓ ball 0 := by
  have e (L : Lin) [Tensor L] [ValuedField L] (N : L.Mod ι) : (lat (relOfMat f) ⊓ (ball 0).prod N).map .fst = N.comap f ⊓ ball 0 := by
    ext x; have := @ball_le_comap L _ _ _ _ _ _ f 0 x
    rw [mem_map_fst, lat, ← ball_prod]; simp [-ball_prod, and_assoc] at this ⊢; tauto
  have b := V.limMod_ball (ι := κ) p le_rfl
  simp only [zero_mul] at b
  rw [← e, ← b, ← V.limMod_prod p, ← V.lim_relOfMat, ← V.limMod_lat p, ← V.limMod_inf p (s := max s 0),
    ← V.limMod_map p _ (.of_forall fun _ => inf_le_left.trans (lat_le_ball _))]
  · exact V.limMod_congr p (by simp [e])
  · filter_upwards [h, p] with i h p
    rw [← ball_prod]; exact Lin.Sub.prod_mono (ball_le_ball (by positivity)) ((ball_le_ball (by gcongr; simp)).trans h)

omit p in
theorem _root_.RankTwoForms.ValuedPow.mod_diag {L : Lin} [Tensor L] [ValuedField L] {c} (V : ValuedPow 𝒰 c L) (q : 0 < c) (M : L.Mod ι) :
    (V.isScalingEmbedding₂ q).mod (M ⊓ ball 0) = ValuedProd.limMod V fun _ => M := by
  obtain ⟨R, rfl⟩ := exists_image M
  rw [limMod_eq V (.of_forall fun _ => q) (.of_forall fun _ => (lat_map_snd R).symm), ← lat_map_snd]; simp [ValuedPow.diag_apply]

end RankTwoForms.ValuedProd
