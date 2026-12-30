import Gln.GaussianModel.SteinbergRankThree.Surface.Variety
import Gln.GaussianModel.SteinbergRankThree.Surface.Uniqueness.WidthAdditivity
import Gln.GaussianModel.SteinbergRankThree.Surface.Uniqueness.Gluing
import Gln.GaussianModel.SteinbergRankThree.Surface.Uniqueness.Product
noncomputable section
namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Hodge Uniqueness

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var)
  {I : Type} [Finite I] {T T' L : Frame Ω G P} {ψ E E₀ : I → Profile G} {α α' β γ : Profile G} {X : Sys Ω} {ε w c Λ : ℝ}

private theorem nearIso_move (m : T ∈ v.frames) (g) (ψ : I → Profile G) (e : 0 < ε) :
    NearIso v.const ε T.space (fun i => T.K v.pt (ψ i)) (T.move g).space fun i => (T.move g).K v.pt (ψ i) := by
  let X : I ⊕ Bool → Ω.Sub Unit := Sum.elim (fun i => T.K v.pt (ψ i)) (cond · T.space ⊥)
  have good (j) : X j ≤ T.space ∧ old v.const (X j) := by
    have x (ψ) := And.intro (T.K_le v.pt ψ) (v.field_le_overfield_const (v.field_K m ψ))
    obtain i | _ | _ := j
    exacts [x _, ⟨bot_le, Class.bot _⟩, by simpa only [T.K_zero] using! x 0]
  have := T.rk_pos
  exact ((NearIso.of_sends (δ := ε / 100) (X := X) (X' := fun j => perm g (X j)) (Q := ⊤) (Q' := ⊤) v.rich (.inr false) (.inr true)
    (by simpa using! Copying.Sends.perm (e := ε / 100 * rk T.space) v.rich (fun j => (good j).2) g (by positivity))
    ⟨v.const_space m, v.const_space (v.move_mem m g), Class.top _, Class.top _⟩ (fun j => ⟨(good j).1, by simp, (good j).2⟩)
    (fun j => ⟨(perm g).mono (good j).1, by simp, (old _).perm_mem g (good j).2⟩) (by simp [X]) (by simpa using! T.space_ne_bot)
    (by rw [inf_top_eq]; exact (T.move g).space_ne_bot) (by positivity) (by simp [X]; positivity)).comp Sum.inl).mono (by linarith)

private theorem nearIso_of_into (s : Sizes S T L ψ E E₀ (7 * ε) Λ α α' β γ) (m : T ∈ v.frames) (m' : T' ∈ v.frames) (n : L ∈ v.frames)
    (w : T'.width = T.width) (e : 0 < ε) (l : 0 < Λ) (z : α ≠ 0) (x : v.const X.source) (big : (1 - 6 * ε) * Λ + 2 * c ≤ X.hull v.const Λ)
    (h : ∀ W ∈ v.frames, W = T ∨ W = T' → ∃ Q Q', v.const Q ∧ v.const Q' ∧ Q ≠ ⊥ ∧ Q' ≠ ⊥ ∧
      Into v.const ε c (X * sys Q ⊥) (v.pad L β * v.pad W α * sys Q' ⊥)) :
    NearIso v.const (10000 * ε) T.space (fun i => T.K v.pt (ψ i)) T'.space fun i => T'.K v.pt (ψ i) := by
  obtain ⟨Q, R, q, r, zq, zr, f⟩ := h T m (.inl rfl)
  obtain ⟨Q', R', q', r', zq', zr', f'⟩ := h T' m' (.inr rfl)
  obtain ⟨C, k, zc, p⟩ := Sys.exists_const_mul r zr q' zq'
  obtain ⟨C', k', -, p'⟩ := Sys.exists_const_mul r' zr' q zq
  replace f := f.mul_const q'
  replace f' := f'.mul_const q
  rw [mul_assoc (_ * _), p] at f
  rw [mul_assoc (_ * _), p', mul_right_comm] at f'
  obtain ⟨N, A, N', A', Θ, a, a', rank, θ, t, near, full⟩ :=
    f.glue f' (Sys.source_mem_mul (Sys.source_mem_mul x (by simpa)) (by simpa)) l.le
  rw [Sys.hull_mul_const v.rich (Sys.source_mem_mul x (by simpa)) (Sys.over_const q' zq') l.le,
    Sys.hull_mul_const v.rich x (Sys.over_const q zq) l.le] at full
  have pos : 0 < exc N A := Sys.rank_sys N A ▸ a ▸
    (((v.over_pad n s.thin.1 (Divisor.area_pos.1 s.pos)).mul (v.over_pad m (s.fits_thin (v.subset m)) z)).mul (Sys.over_const k zc)).pos
  obtain ⟨g, _, _, b⟩ := s.exists_fills m n k a
  obtain ⟨g', _, _, b'⟩ := (s.of_width (v.subset m') (v.subset n) w rfl).exists_fills m' n k' a'
  rw [← rank] at b'
  have iso := b.nearIso b' w l.le θ t (by grw [near]; linarith [mul_pos e (mul_pos l pos)])
    (by grw [← full, ← big]; linarith) (by positivity) (by positivity)
  exact (((v.nearIso_move m g ψ e).trans iso fun _ => Frame.K_le _ _ _).trans
    ((v.nearIso_move m' g' ψ e).symm (fun _ => Frame.K_le _ _ _) fun _ => Frame.K_le _ _ _) fun _ => Frame.K_le _ _ _).mono (by linarith)

variable [v.Pointed]

theorem frequently_nearIso (e : 0 < ε) : ∃ᶠ w in atTop, ∀ T ∈ v.frames, ∀ T' ∈ v.frames, T.width = w → T'.width = w →
    ∀ (I : Type) [Finite I] (ψ : I → Profile G), (∀ i, S.Fits T (ψ i)) →
      NearIso v.const ε T.space (fun i => T.K v.pt (ψ i)) T'.space fun i => T'.K v.pt (ψ i) := by
  obtain ⟨δ, d, l, l'⟩ : ∃ δ > 0, 7 * δ ≤ 1 ∧ 10000 * δ ≤ ε := ⟨min ε 1 / 10000, by positivity, by grind⟩
  obtain ⟨η, ⟨p, q⟩, maps⟩ := (Eventually.and (Ioo_mem_nhdsGT (by positivity : 0 < 7 * δ / 8))
    (v.variety.frequently_mapsInto_pad (v.isAdditive v.tower.small) d)).exists
  refine tendsto_natCast_atTop_atTop.frequently ((maps.and_eventually (eventually_gt_atTop 0)).mono ?_)
  rintro n ⟨⟨X, x, vol, maps⟩, pos⟩ T m T' m' w w' I _ ψ f
  obtain ⟨L, k, narrow⟩ := v.exists_frame (w := η * n) (by positivity)
  simp only [Stage.eventually_pads, Level.thin_bot] at maps vol
  obtain ⟨E, E₀, sizes⟩ := exists_sizes f (v.subset k) (by positivity) l (by grw [narrow, w, q])
  have nz : ∀ᶠ α : Profile G in thin G, α ≠ 0 := by simpa using (⊥ : Level G).thin_ne_zero
  obtain ⟨α, ⟨α', γ, c, ⟨c₁, c₂⟩, sizes⟩, z, a, b⟩ := (sizes.and (nz.and ((maps T m w).and (maps T' m' w')))).exists
  obtain ⟨β, s, vol, a, b⟩ := (sizes.and ((vol L k narrow).and ((a L k narrow).and (b L k narrow)))).exists
  rw [w] at s
  have unit : 0 < 1 / β.area * n ^ 2 := by have := s.pos; positivity
  generalize 1 / β.area * n ^ 2 = κ at *
  refine (v.nearIso_of_into (X := v.pad L β * X) (c := δ * κ) s m m' k (w'.trans w.symm) d (by positivity) z
    (Sys.source_mem_mul (v.source_pad k β) x.over.source) ?_ ?_).mono l'
  · rw [Stage.variety_const] at vol
    grw [← Sys.mul_hull_le unit.le (by positivity) c₂, ← vol]
    linarith [mul_le_mul_of_nonneg_left c₁ (mul_pos d unit).le, mul_pos d unit]
  · rintro W - (rfl | rfl)
    exacts [let ⟨_, _, q, z, s, r, l, h⟩ := a; exists_into q z s r l h, let ⟨_, _, q, z, s, r, l, h⟩ := b; exists_into q z s r l h]

theorem frequently_nearIso_smul (p : 0 < w) (s : ∀ i, tsupport (ψ i) ⊆ S.nhd) (b : ∀ i, S.bound * (ψ i).peak ≤ w) (e : 0 < ε) :
    ∃ᶠ t : ℝ in atTop, ∀ T ∈ v.frames, ∀ T' ∈ v.frames, T.width = t * w → T'.width = t * w →
      NearIso v.const ε T.space (fun i => T.K v.pt (t • ψ i)) T'.space fun i => T'.K v.pt (t • ψ i) := by
  refine (tendsto_id.atTop_div_const p).frequently ((v.frequently_nearIso e).mono fun u h T m T' m' x y => ?_)
  rw [id, div_mul_cancel₀ _ p.ne'] at *
  have : 0 < u := x ▸ T.width_pos
  refine h T m T' m' x y I _ fun i => ⟨v.subset m, (Divisor.tsupport_smul_subset _ _).trans (s i), ?_⟩
  grw [Divisor.peak_smul, max_eq_left (div_pos this p).le, mul_left_comm, b, x, div_mul_cancel₀ _ p.ne']

end SteinbergRankThree.Surface.Var
