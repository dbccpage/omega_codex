import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.FarFunctional.NearlyKilledModules

noncomputable section
namespace SteinbergForms.Canonical.Limit
open Lifting Finset Filter Topology CategoryTheory Limits RamanujanBound Degrees Nets
variable {C : LenCat ℚ} {W X Y Z : C} {e : ℝ}

theorem rank_three {a : W ⟶ X} {b : X ⟶ Y} {c : Y ⟶ Z} (z : a ≫ b ≫ c = 0) : rank (a ≫ b) + rank (b ≫ c) ≤ rank b := by
  have := rank_comp_le_right (kernel.lift _ a z) (kernel.ι _ ≫ b)
  rw [kernel.lift_ι_assoc] at this; linarith [rank_comp_eq b c]

theorem rank_pencil {f g : X ⟶ Y} (h : ∀ t : ℚ, rank (g + t • f) ≤ e) : rank f + rank (kernel.ι f ≫ g ≫ cokernel.π f) ≤ e := le_of_not_gt fun lt => by
  obtain ⟨k, l⟩ := exists_lt_nsmul (sub_pos.2 lt) (len X)
  suffices ∃ (Z : C) (w : Z ⟶ X) (d : Z ⟶ Z), k • (rank f + rank (kernel.ι f ≫ g ≫ cokernel.π f) - e) ≤ rank w ∧ w ≫ g = d ≫ w ≫ f ∧ ∀ t ≥ k, Epi (d + (t : ℚ) • 𝟙 Z) from
    let ⟨_, w, _, h, _⟩ := this; l.not_ge (h.trans (rank_le_tgt w))
  clear l
  induction k with
  | zero => exact ⟨X, 0, (1 : ℚ) • 𝟙 X, by simp, by simp, fun t _ => by
      rw [← add_smul]; have := invertibleOfNonzero (show (1 + t : ℚ) ≠ 0 by positivity); infer_instance⟩
  | succ k ih =>
    obtain ⟨Z, w, d, l, z, epi⟩ := ih
    have o : kernel.ι (g + (k : ℚ) • f) ≫ g = -(k : ℚ) • kernel.ι _ ≫ f := by
      rw [neg_smul, eq_neg_iff_add_eq_zero, ← Linear.comp_smul, ← Preadditive.comp_add, kernel.condition]
    refine ⟨_, biprod.desc w (kernel.ι (g + (k : ℚ) • f)), biprod.map d (-(k : ℚ) • 𝟙 _), ?_, by ext <;> simp [z, o], fun t l => ?_⟩
    · have := epi k le_rfl
      have a := rank_three (a := biprod.inr) (b := biprod.desc w (kernel.ι (g + (k : ℚ) • f))) ((biprod.inr_desc_assoc ..).trans (kernel.condition _))
      have b := rank_comp_le_right biprod.inl (biprod.desc w (kernel.ι (g + (k : ℚ) • f)) ≫ (g + (k : ℚ) • f))
      have c := rank_add_rank_le (f := kernel.lift f (kernel.ι (w ≫ f) ≫ w) (by simp)) (g := kernel.ι f ≫ g ≫ cokernel.π f) (by simp [reassoc_of% z])
      rw [biprod.inr_desc, rank_of_mono (kernel.ι _), len_kernel] at a
      rw [biprod.inl_desc_assoc, show w ≫ (g + (k : ℚ) • f) = (d + (k : ℚ) • 𝟙 Z) ≫ w ≫ f by simp [z], rank_epi_comp] at b
      rw [← rank_comp_mono _ (kernel.ι f), kernel.lift_ι, len_kernel] at c
      rw [succ_nsmul]; linarith [rank_comp_eq w f, h k]
    · have := epi t (by omega); have := invertibleOfNonzero (sub_ne_zero.2 (Nat.cast_lt (α := ℚ).2 l).ne')
      rw [show _ + _ = biprod.map (d + (t : ℚ) • 𝟙 Z) ((t - k : ℚ) • 𝟙 (kernel (g + (k : ℚ) • f))) by ext <;> simp [sub_smul, neg_add_eq_sub]]; infer_instance

theorem exists_hall [CauchyComplete C] (S : Submodule ℚ (X ⟶ Y)) (h : ∀ s ∈ S, rank s ≤ e) :
    ∃ (U Q : C) (i : U ⟶ X) (π : Y ⟶ Q), isoError i ≤ 2 * e ∧ isoError π ≤ 2 * e ∧ ∀ s ∈ S, i ≫ s ≫ π = 0 := by
  let T := (Σ U, U ⟶ X) × Σ Q, Y ⟶ Q
  let m (x : T) (s : X ⟶ Y) := x.1.2 ≫ s ≫ x.2.2
  let next (x : T) (s) : T := (⟨_, kernel.ι (m x s) ≫ x.1.2⟩, ⟨_, x.2.2 ≫ cokernel.π (m x s)⟩)
  have H (x : T) (b : ℝ) : ∃ s ∈ S, (∀ t ∈ S, rank (m x t) ≤ b) → ∀ t ∈ S, rank (kernel.ι (m x s) ≫ m x t ≫ cokernel.π (m x s)) ≤ b / 2 := by
    by_cases! c : ∀ s ∈ S, rank (m x s) ≤ b / 2; · exact ⟨0, zero_mem _, fun _ t i => (rank_comp_comp_le ..).trans (c t i)⟩
    obtain ⟨s, i, l⟩ := c
    exact ⟨s, i, fun h t j => by linarith [rank_pencil (f := m x s) (g := m x t) fun q => by simpa [m] using h _ (add_mem j (S.smul_mem q i))]⟩
  choose s mem half using H
  let x (k : ℕ) : T := k.rec (⟨_, 𝟙 X⟩, ⟨_, 𝟙 Y⟩) fun k x => next x (s x (e / 2 ^ k))
  let f (k) := m (x k) (s (x k) (e / 2 ^ k))
  have B (k) : ∀ t ∈ S, rank (m (x k) t) ≤ e / 2 ^ k := by
    induction k with
    | zero => exact fun t i => (rank_comp_comp_le ..).trans (by simpa using h t i)
    | succ k ih => exact fun t i => by change rank (m (next (x k) _) t) ≤ _; simpa [m, next, pow_succ, div_div] using half _ _ ih t i
  have a (k) : isoError (kernel.ι (f k)) ≤ e / 2 ^ k := le_trans (by rw [isoError_eq, rank_of_mono (kernel.ι _), len_kernel]; linarith) (B k _ (mem (x k) (e / 2 ^ k)))
  have b (k) : isoError (cokernel.π (f k)) ≤ e / 2 ^ k := le_trans (by rw [isoError_eq, rank_of_epi (cokernel.π _), len_cokernel]; linarith) (B k _ (mem (x k) (e / 2 ^ k)))
  have sum : Summable fun k : ℕ => e / 2 ^ k := by simpa using summable_geometric_two' (e * 2)
  obtain ⟨U, i, hi, ti⟩ := CauchyComplete.cone (X := fun k => (x k).1.1) (fun k => kernel.ι (f k)) (sum.of_nonneg_of_le (by simp) a)
  obtain ⟨Q, π, hπ, tπ⟩ := CauchyComplete.cocone (X := fun k => (x k).2.1) (fun k => cokernel.π (f k)) (sum.of_nonneg_of_le (by simp) b)
  have E (k) : i k ≫ (x k).1.2 = i 0 ∧ (x k).2.2 ≫ π k = π 0 ∧ isoError (x k).1.2 ≤ 2 * (e - e / 2 ^ k) ∧ isoError (x k).2.2 ≤ 2 * (e - e / 2 ^ k) := by
    induction k with
    | zero => exact ⟨Category.comp_id _, Category.id_comp _, (isoError_of_isIso (𝟙 X)).trans_le (by simp), (isoError_of_isIso (𝟙 Y)).trans_le (by simp)⟩
    | succ k h => exact ⟨((reassoc_of% hi k) _).trans h.1, (Category.assoc ..).trans ((_ ≫= hπ k).trans h.2.1),
        (isoError_comp_le ..).trans ((add_le_add (a k) h.2.2.1).trans_eq (by ring)), (isoError_comp_le ..).trans ((add_le_add h.2.2.2 (b k)).trans_eq (by ring))⟩
  have t := (sum.tendsto_atTop_zero.const_sub e).const_mul 2
  exact ⟨U, Q, i 0, π 0, (ge_of_tendsto' (ti.add t) fun k => (E k).1 ▸ (isoError_comp_le ..).trans (add_le_add le_rfl (E k).2.2.1)).trans (by simp),
    (ge_of_tendsto' (t.add tπ) fun k => (E k).2.1 ▸ (isoError_comp_le ..).trans (add_le_add (E k).2.2.2 le_rfl)).trans (by simp), fun s j =>
      rank_eq_zero_iff.1 ((rank_nonneg _).antisymm' (ge_of_tendsto' sum.tendsto_atTop_zero fun k => by
        simpa [m, ← (E k).1, ← (E k).2.1] using (rank_comp_comp_le (i k) _ (π k)).trans (B k s j)))⟩

variable {n : ℕ} {A : Nets (Fin 2) n}

def Faint (N : A.Mod C) (I : (Fin 2 → ℕ) → Submodule ℚ A.B) (W : ℕ) (e : ℝ) : Prop := ∀ a, ∀ d ≥ 1, a + d ∈ window _ W → ∀ s ∈ I d, rank (N.act a (a + d) s) ≤ e

theorem Faint.exists_sub [CauchyComplete C] {N : A.Mod C} {P : A.Parts} {p V} (h : Faint N (P.ideal p) V e) (pos : 0 ≤ e) : letI E := 2 * (#(window (Fin 2) V) ^ 2 * e)
    ∃ (M : A.Mod C) (u : M ⟶ N), (∀ a, Mono (u.app a)) ∧ ∀ a ∈ window _ V, isoError (u.app a) ≤ E ∧ HasShortJointImage M (P.ideal p) 1 a E := by
  classical
  let X (a : window (Fin 2) V) := N.obj a
  let I (a b : Fin 2 → ℕ) := if a + 1 ≤ b then P.ideal p (b - a) else ⊥
  have hom {a b s} (m : s ∈ I a b) : s ∈ A.hom a b ∧ (b ∈ window _ V → rank (N.act a b s) ≤ e) := by
    dsimp only [I] at m; split_ifs at m with l; swap; · simp_all
    obtain ⟨d, rfl⟩ := exists_add_of_le (le_self_add.trans l)
    rw [add_tsub_cancel_left] at m; exact ⟨Forms.mem_hom ((P.isIdeal p).le _ m) rfl, fun w => h a d (le_of_add_le_add_left l) w s m⟩
  let S : Submodule ℚ (⨁ X ⟶ ⨁ X) := {
    carrier := {f | ∀ a b : window (Fin 2) V, ∃ s ∈ I a b, biproduct.ι X a ≫ f ≫ biproduct.π X b = N.act a b s}
    zero_mem' _ _ := ⟨0, by simp⟩
    add_mem' p q a b := let ⟨s, m, x⟩ := p a b; let ⟨t, k, y⟩ := q a b; ⟨s + t, add_mem m k, by simp [x, y, N.act_add (hom m).1 (hom k).1]⟩
    smul_mem' c _ p a b := let ⟨s, m, x⟩ := p a b; ⟨c • s, Submodule.smul_mem _ c m, by simp [x, N.act_smul c (hom m).1]⟩ }
  obtain ⟨U, Q, i, π, ei, eπ, zero⟩ := exists_hall (e := #(window (Fin 2) V) ^ 2 * e) S fun f m => by
    rw [← Category.id_comp f, ← Category.comp_id f, ← biproduct.total, Preadditive.sum_comp]; simp only [Preadditive.comp_sum]
    refine (rank_sum_le ..).trans ((sum_le_card_nsmul _ _ _ fun a _ => (rank_sum_le ..).trans (sum_le_card_nsmul _ _ e fun b _ => ?_)).trans (by simp [sq, mul_assoc]))
    obtain ⟨s, m, x⟩ := m a b
    rw [Category.assoc, reassoc_of% x]; exact (rank_comp_comp_le ..).trans ((hom m).2 b.2)
  choose Z u span _ using fun b => exists_cokernel fun x : Σ a : window (Fin 2) V, A.hom a b => i ≫ biproduct.π X x.1 ≫ N.act x.1 b x.2
  have kill {b s} (a : window (Fin 2) V) (m : s ∈ A.hom a b) := (span b _).1 (cokernel.condition _) ⟨a, s, m⟩
  have st (a b s) (m : s ∈ A.hom a b) : (Abelian.image.ι (u a) ≫ N.act a b s) ≫ cokernel.π (u b) = 0 := (Category.assoc ..).trans <|
    Abelian.image_ι_comp_eq_zero ((span a _).2 fun x => by simpa [N.act_mul m x.2.2] using kill x.1 (A.degrees.mul_mem m x.2.2))
  let M : A.Mod C := .ofPartial (fun a => Abelian.image (u a)) (fun a b s m => kernel.lift _ _ (st a b s m)) (fun _ => by ext; simp)
    (fun p q => by ext; simp [N.act_add p q]) fun p q => by ext; simp [N.act_mul p q]
  let v : M ⟶ N := ⟨fun a => Abelian.image.ι (u a), fun m => by simp [M, m]⟩
  rw [isoError_eq] at ei eπ
  refine ⟨M, v, fun _ => inferInstance, fun a w => ⟨?_, fun {J} _ b s m => ?_⟩⟩
  · have x := rank_add_rank_le (f := i) (g := biproduct.π X ⟨a, w⟩ ≫ cokernel.π (u a)) (by simpa [X] using kill ⟨a, w⟩ (A.degrees.one_mem a))
    have y : len (M.obj a) = _ := len_kernel (cokernel.π (u a))
    rw [rank_epi_comp] at x; rw [isoError_eq, rank_of_mono]; linarith [rank_le_src i]
  have x := rank_add_rank_le (f := (biproduct.desc fun j => M.act (b j) a (s j)) ≫ v.app a ≫ biproduct.ι X ⟨a, w⟩) (g := π) (biproduct.hom_ext' _ _ fun j => by
    obtain ⟨d, one, e, m⟩ := m j
    have k := Forms.mem_hom ((P.isIdeal p).le _ m) e
    simp only [Category.assoc, biproduct.ι_desc_assoc, comp_zero]; rw [reassoc_of% v.comm k]
    refine Abelian.image_ι_comp_eq_zero ((span _ _).2 fun ⟨c, r, h⟩ => ?_)
    have : s j * r ∈ I c a := by
      obtain rfl | ⟨d', e', h⟩ := Forms.hom_cases h; · simp
      simpa [I, ← e, ← e', add_assoc, le_add_left one, add_comm d] using (P.isIdeal p).mul_right m h
    simpa [N.act_mul k h] using zero (biproduct.π X c ≫ N.act c a (s j * r) ≫ biproduct.ι X ⟨a, w⟩) fun x y => by
      obtain rfl | z := eq_or_ne x c; swap; · exact ⟨0, by simp [z]⟩
      obtain rfl | z := eq_or_ne ⟨a, w⟩ y; exacts [⟨_, this, by simp [X]⟩, ⟨0, by simp [z]⟩])
  rw [rank_comp_mono] at x; linarith [rank_le_tgt π]

theorem exists_faint (n W U : ℕ) {ν : Sides Unit (Fin 2)} (h : ∀ p, ν p ∈ Nets.within (Fin 2) U) : ∀ᶠ V : ℕ in atTop, ∀ {A : Nets (Fin 2) n} {P : A.Parts}
    (F : Functional (fun _ => P) ν W) {C : LenCat ℚ} {N : A.Mod C} (p e), N.Torsion P.ϖ → Faint N (P.ideal p) V e →
      |F N.ranks - ν (fun _ => p) fun a => len (N.obj a)| ≤ V * (A.defect V N + e) := by
  obtain ⟨T, slim⟩ := exists_bound_of_hasShortJointImage n W U h
  obtain ⟨R, near⟩ := exists_transfer n W U T h
  refine (eventually_ge_atTop (T + R + 1 + (R + T * (R + 1)) * (1 + 2 * #(window (Fin 2) (T + R)) ^ 2))).mono fun V big A P F C N p e tor faint => ?_
  have pe : 0 ≤ e := (rank_nonneg _).trans (faint 0 1 le_rfl (mem_window.2 fun _ => by simp; omega) 0 (zero_mem _))
  obtain ⟨D, _, ⟨G⟩⟩ := Toric.exists_complete C
  obtain ⟨M, u, mono, H⟩ := Faint.exists_sub (N := N.map G.toFunctor) (P := P) (p := p) (V := T + R) (fun a d l m s i =>
    ((rank_map G.toFunctor _).trans (one_mul _)).trans_le (faint a d l (mem_window.2 fun k => (mem_window.1 m k).trans (by omega)) s i)) pe
  have t : Tors (fun _ : Unit => P) (N.map G.toFunctor) := Tors.map (fun _ => tor) _
  have t' : M.Torsion P.ϖ := (t ()).imp fun k z a => (cancel_mono (u.app a)).1 (by rw [u.comm (P.pow_hom k a), z]; simp)
  have pd := A.defect_nonneg V N
  obtain ⟨E, hE⟩ : ∃ E, E = A.defect V N + 2 * (#(window (Fin 2) (T + R)) ^ 2 * e) := ⟨_, rfl⟩
  have le := hE ▸ le_add_of_nonneg_left (a := 2 * (#(window (Fin 2) (T + R)) ^ 2 * e)) pd
  obtain ⟨⟨a, -⟩, b⟩ := near F u (fun _ => t') t (.inr (by rw [defect_map, one_mul]; exact (A.defect_mono N (show R ≤ V by omega)).trans (hE ▸ le_add_of_nonneg_right (by positivity))))
    fun a m => (H a (mem_window.2 fun k => le_add_left (mem_window.1 m k))).1.trans le
  have c := slim F p _ t' fun a m => (H a (mem_window.2 fun k => le_add_right (mem_window.1 m k))).2
  grw [a, le] at c; rw [N.ranks_map, one_smul] at b
  simp only [show ∀ a, len ((N.map G.toFunctor).obj a) = _ from fun _ => Scales.len_obj (F := G.toFunctor) _, one_mul] at b
  refine (sub_le_iff_le_add.1 ((abs_sub_abs_le_abs_sub _ _).trans ((abs_sub_comm ..).trans_le (b fun _ => p)))).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_add_self.trans big)) (by positivity)))
  grw [c, hE]; push_cast; rw [← sub_nonneg]; ring_nf; positivity

end SteinbergForms.Canonical.Limit
