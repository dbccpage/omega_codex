import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.KleimanUpper

noncomputable section
namespace FormsAsCovers.Blur.Image
open GaussianFoundations.Laurent QuaternionForms Function Set
open Grand.Variety (ev od)
open Gens (all)
open scoped ENNReal NNReal

variable {R R₂ ι 𝔾 : Type} [Sections R] [OpField R₂] [Group 𝔾] [MulSemiringAction 𝔾 R] [Finite ι] {𝒮 : ℝ × ℝ → AddSubgroup R₂} {B : Space₂ 𝒮} {x : R →ₒ R₂}
  {𝔫 : Gens R₂} {γ : 𝔾 → R₂ ≃+* R₂} {t u T C a r ρ L ε : ℝ} {b : ι → ℝ} {P : ι → R} {A s s' : R}

theorem len_singles_corner (Y : Space R) {𝔯 : Set (ℝ × R)} {Z} (c : A ∈ consts R) (i : A * A = A) (h : ∀ p ∈ 𝔯, p.2 ∈ sec R p.1 ∧ A * p.2 = p.2) (z : Z ≤ Y.Γ T) :
    Y.G (.pi univ fun _ : Unit => Y.Γ T) (spanOf Y.Γ (singles₁ fun _ => insert (0, 1 - A) 𝔯) T ⊔ .pi univ fun _ => Z) =
      Y.G (Y.im A T) (ideal₁ Y Y.Γ 𝔯 T ⊔ Y.times A Z) := by
  have e (X : Submodule Y.Λ Y.Amb) : (Submodule.pi univ fun _ : Unit => X).map (.proj ()) = X :=
    le_antisymm (Submodule.map_le_iff_le_comap.2 fun _ m => m () trivial) fun ξ m => ⟨fun _ => ξ, fun _ _ => m, rfl⟩
  rw [spanOf_singles₁, ← Y.G.map_eq (f := .proj ()) (Equiv.funUnique ..).injective, Submodule.map_sup, e, e, e, ideal₁, iSup_insert, sub_zero]
  refine len_corner Y c i (iSup₂_le fun p m => ?_) z
  simpa only [(h p m).2, add_sub_cancel] using Y.im_mul_le A (h p m).1 (T - p.1)

theorem Space₂.image_one_le (N : Space₂ 𝒮) (Z φ) (𝔞 𝔟 : Gens R₂) (D) :
    N.image Z (.map φ {(0, 1)}) 𝔞 (.map φ {(0, 1)}) D ≤ N.G (N.Γ D) (N.ideal N.Γ 𝔟 D ⊔ Z D) + N.excess 𝔟 𝔞 D := by
  have top (X) : N.ideal X (.map φ {(0, 1)}) D = X D := by ext; simp [Space₂.ideal, Gens.map]
  rw [image, top, top]
  exact (N.G.triangle ..).trans (add_le_add le_rfl ((N.G.sup_sup ..).trans (by simp [excess])))

set_option maxHeartbeats 400000 in
theorem HasImage.lower {Y : Geometry R} (h : HasImage B Y.toSpace x) (mem : ∀ l, P l ∈ sec R (b l)) (k : Translates B Y.toSpace x γ) (hom : Y.Uniform 𝔾 C)
    (ample : Y.Ample) (pt : 0 < t) (pu : 0 < u) (pT : 0 < T) (le : C * u ≤ T) (sub : 𝔫 ⊆ all 𝒮) (deg : ∀ p ∈ 𝔫, p.1.2 ∈ Ico 0 T) (hi : r ≤ 1)
    (count : B.G (B.Γ (t, u)) (B.ideal B.Γ 𝔫 (t, u)) < .ofReal r * B.G (B.Γ (t, u)) ⊥) (pa : T < a) (pρ : 0 ≤ ρ)
    (long : .ofReal (r * (B.G (B.Γ (t, T + a + u)) ⊥).toReal - ρ * (B.G (B.Γ (t, u)) ⊥).toReal) ≤ B.G (B.Γ (t, T + a + u)) (B.ideal B.Γ 𝔫 (t, T + a + u)))
    (ms : s ∈ sec R T) (ms' : s' ∈ sec R a)
    (inj : ∀ (g : 𝔾) (h h' : 𝔖), L ≤ (B.G ((B.Γ (t, T)).map (DistribSMul.toLinearMap B.Λ B.Amb (ev (x (g • (h' • s' * h • s))))))
      (B.odd (0, b ·) (x <| P ·) (t, T + a + T))).toReal)
    (cont : ContinuousAt (fun T => (B.G (B.Γ (t, T)) (B.odd (0, b ·) (x <| P ·) (t, T))).toReal) T) (p : 0 < ε) :
    ∃ g, .ofReal (r * L - ρ * (B.G (B.Γ (t, T)) (B.odd (0, b ·) (x <| P ·) (t, T))).toReal - ε) ≤
      (B.even h.algebra).G ((B.even h.algebra).Γ (t, T)) ((B.even h.algebra).ideal (B.even h.algebra).Γ (𝔫.map (γ g)) (t, T) ⊔ B.odd (0, b ·) (x <| P ·) (t, T)) := by
  let M := cokernel Y.toSpace mem
  obtain ⟨δ, pδ, small⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 count
  obtain ⟨𝔞, l₁, f₁, n₁, e₁⟩ := B.exists_finite sub (t, u) (ENNReal.coe_pos.2 pδ)
  obtain ⟨𝔟, l₂, f₂, n₂, e₂⟩ := B.exists_finite sub (t, T) (ENNReal.ofReal_pos.2 (half_pos p))
  obtain ⟨𝔪, l, fin, ne, e₁, e₂⟩ : ∃ 𝔪 ⊆ 𝔫, 𝔪.Finite ∧ (∀ p ∈ 𝔪, p.2 ≠ 0) ∧ B.excess 𝔫 𝔪 (t, u) ≤ δ ∧ B.excess 𝔫 𝔪 (t, T) ≤ .ofReal (ε / 2) :=
    ⟨_, union_subset l₁ l₂, f₁.union f₂, fun p m => m.elim (n₁ p) (n₂ p), (B.G.anti_right (B.ideal_mono subset_union_left)).trans e₁,
      (B.G.anti_right (B.ideal_mono subset_union_right)).trans e₂⟩
  obtain ⟨c, pc, e⟩ := h.image pt
  have all : ∀ p ∈ insert (0, 1) 𝔪, 0 ≤ p.1.1 ∧ p.2 ∈ 𝒮 p.1 := forall_mem_insert.2 ⟨⟨le_rfl, h.algebra.one_mem⟩, fun p m => ⟨h.nonneg (sub (l m)) (ne p m), sub (l m)⟩⟩
  replace e (T') := e ({0, T, u, T + a + u, T + a + T, a + T, T'} ∪ range b) _ (toFinite _).countable (fin.insert _).countable all
  have pos : 0 < (B.G (B.Γ (t, u)) ⊥).toReal := ENNReal.toReal_pos (fun z => by simp [z] at count) (B.finite _)
  replace cont : ContinuousAt M.size T := by
    convert (cont.mul_const (Y.len (Y.Γ u))).div_const (B.G (B.Γ (t, u)) ⊥).toReal using 2 with T'
    obtain ⟨Φ, i⟩ := e T'
    rw [eq_div_iff pos.ne', h.len_Γ i (.inl rfl) (by simp) (by simp), h.size mem i (.inl rfl) (by simp) (by simp) (by simp),
      ENNReal.toReal_ofReal (mul_nonneg (by positivity) (Y.len_nonneg _)), ENNReal.toReal_ofReal (mul_nonneg (b := M.size T') (by positivity) ENNReal.toReal_nonneg)]
    ring
  obtain ⟨Φ, i⟩ := e 0
  have one : (0, 1) ∈ insert (0, 1) 𝔪 := .inl rfl
  have top (N : Space₂ 𝒮) (X D) : N.ideal X {(0, 1)} D = X D := by ext; simp [Space₂.ideal]
  have rel : ∀ p ∈ push Φ 𝔪, p.2 ∈ sec R p.1 ∧ Φ 0 1 * p.2 = p.2 := forall_mem_image.2 fun _ m => ⟨i.mem (.inr m), i.one_mul ..⟩
  have coker {T'} (m : T' ∈ {0, T, u, T + a + u, T + a + T, a + T, 0} ∪ range b) : B.G (B.Γ (t, T')) (B.ideal B.Γ 𝔪 (t, T')) =
      .ofReal c * Y.G (.pi univ fun _ : Unit => Y.Γ T') (spanOf Y.Γ (singles₁ fun _ => insert (0, 1 - Φ 0 1) (push Φ 𝔪)) T') := by
    have := len_singles_corner (T := T') Y.toSpace i.const i.idem rel bot_le
    rw [Submodule.pi_univ_bot, sup_bot_eq, Space.times.eq_1 _ _ ⊥, Submodule.map_bot, sup_bot_eq] at this
    rw [this, ← top B B.Γ, ← Space₂.excess, i.excess_eq m h (by simp) (all · · |>.2) (finite_singleton _) fin (by simp) (by simp), ideal₁, push, image_singleton,
      iSup_singleton, Prod.snd_zero, sub_zero]
  replace count := ((B.G.triangle ..).trans (add_le_add le_rfl e₁)).trans_lt small
  replace long := long.trans (B.G.anti_right (B.ideal_mono l))
  rw [coker (by simp), h.len_Γ i one (by simp) (by simp)] at count long
  rw [h.len_Γ i one (by simp) (by simp)] at long
  simp only [fun T => ENNReal.toReal_ofReal (mul_nonneg (a := c * ‖Φ 0 1‖) (by positivity) (Y.len_nonneg (Y.Γ T)))] at long
  have degs := singles₁_mem (𝔯 := fun _ : Unit => insert (0, 1 - Φ 0 1) (push Φ 𝔪)) (Q := (· ∈ Ico 0 T)) fun _ =>
    forall_mem_insert.2 ⟨⟨⟨le_rfl, pT⟩, const_mem (sub_mem (one_mem _) i.const)⟩, forall_mem_image.2 fun p m => ⟨deg p (l m), i.mem (.inr m)⟩⟩
  obtain ⟨g, main⟩ := exists_lower (Rel := singles₁ fun _ : Unit => insert (0, 1 - Φ 0 1) (push Φ 𝔪))
    (r := r * ‖Φ 0 1‖) (ρ := ρ * ‖Φ 0 1‖) (L := L / (c * ‖Φ 0 1‖)) k.sym k.strong hom M
    (finite_iUnion fun _ => ((fin.image _).insert _).image _) (degs · · |>.2) ample pu le pT (degs · · |>.1)
    (by simpa using (mul_le_of_le_one_left (norm_nonneg _) hi).trans (GaussianFoundations.Laurent.rank_le_one (Φ 0 1)))
    (lt_of_mul_lt_mul_left' (count.trans_eq (by
      rw [← ENNReal.ofReal_mul' (mul_nonneg (by positivity) (Y.len_nonneg _)), ← ENNReal.ofReal_mul pc.le]; ring_nf))) pa (by positivity)
    ((ENNReal.mul_le_mul_iff_right (by simpa) ENNReal.ofReal_ne_top).1 (long.trans_eq' (by rw [← ENNReal.ofReal_mul pc.le]; ring_nf))) ms ms'
    (fun g π π' => div_le_of_le_mul₀ (by positivity) ENNReal.toReal_nonneg <| (inj g π π').trans_eq <| by
      have := h.len_im (T := T + a + T) mem i one (by simp) (by simp) (by simp) (k.sym.sec g (mul_mem_sec (Image.copy_mem π' ms') (Image.copy_mem π ms)))
      rw [show T + a + T - (a + T) = T by ring] at this
      rw [this, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_comm]; rfl) cont (div_pos (half_pos p) pc)
  have nA : ‖Φ 0 1‖ ≠ 0 := fun z => by simp [h.len_Γ (T := u) i one (by simp) (by simp), z] at pos
  rw [map_singles₁] at main
  simp only [image_insert_eq, Prod.map_apply, id, smul_sub, smul_one, k.sym.const g i.const] at main
  rw [len_singles_corner M.toSpace i.const i.idem (forall_mem_image.2 fun p m => ⟨k.sym.sec g (rel p m).1,
    by simpa [k.sym.const g i.const] using congrArg (g • ·) (rel p m).2⟩) (M.le T)] at main
  have eq := i.image_eq (T := T) (by simp) (by simp) mem h k (by simp) (all · · |>.2) g (finite_singleton (0, 1)) fin (finite_singleton (0, 1)) (by simp) (by simp) (by simp)
  have unit (X) : ideal₁ M.toSpace X (Prod.map id (g • ·) '' push Φ {(0, 1)}) T = M.times (Φ 0 1) (X T) := by simp [ideal₁, push, k.sym.const g i.const]
  dsimp only at eq
  rw [unit, unit] at eq
  replace main := (mul_le_mul_right main (.ofReal c)).trans (eq.ge.trans (((B.even h.algebra).image_one_le _ _ _ (𝔫.map (γ g)) _).trans
    (add_le_add le_rfl (((k.respects g).even_excess _ sub (l.trans sub) _).trans_le e₂))))
  rw [← tsub_le_iff_right, ← ENNReal.ofReal_mul pc.le, ← ENNReal.ofReal_sub _ (half_pos p).le] at main
  refine ⟨g, main.trans_eq' (congrArg _ ?_)⟩
  rw [h.size mem i one (by simp) (by simp) (by simp), ENNReal.toReal_ofReal (mul_nonneg (b := M.size T) (by positivity) ENNReal.toReal_nonneg)]
  field_simp; ring

end FormsAsCovers.Blur.Image
