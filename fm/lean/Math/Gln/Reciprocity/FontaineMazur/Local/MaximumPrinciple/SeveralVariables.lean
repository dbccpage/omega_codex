import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.Mean
import Gln.Reciprocity.FontaineMazur.Registers.Model

noncomputable section

open Set MetricLattice RealFiltration

namespace FontaineMazurTheory.Local.Principle

variable {Λ : DepthSpace} {G : Ground Λ} {δ δ' : Λ} {ω ε ε' : ℝ} {A B A' B' : Set (RealFiltration G.Sub)}

def near (ω ε : ℝ) (B : Set (RealFiltration G.Sub)) : Set (RealFiltration G.Sub) :=
  {x | x.IsBounded (ε / ω) ∧ ∃ y ∈ B, dist x y ≤ ε}

theorem sum_mem_near : ∀ x ∈ near ω ε B, ∀ y ∈ near ω ε' B',
    G.tensor.sum x y ∈ near ω (ε + ε') (image2 G.tensor.sum B B') := by
  rintro x ⟨bx, x', hx, dx⟩ y ⟨by', y', hy, dy⟩
  refine ⟨add_div ε ε' ω ▸ G.tensor.isBounded_sum bx by', _, mem_image2_of_mem hx hy, ?_⟩
  grw [Tensor.dist_sum_le, dx, dy]
  simp

def IsBridge (δ' δ : Λ) (e : ℝ) (m n : (RealFiltration G.Sub → ℝ) → ℝ) (Θ : RealFiltration G.Sub) (Z : G.Sub) : Prop :=
  ∀ X T, G.tensor.right X ≤ T → ∃ T', G.tensor.left Z ⊔ G.tensor.right X ≤ T' ∧ ∀ w ρ, w.IsBounded ρ →
    (1 - val Z) * (m (fun y => coweight δ' T (G.tensor.sum y w)) - e * (1 - val X)) ≤
      coweight δ' T' (G.tensor.sum Θ w) ∧
    coweight δ T' (G.tensor.sum Θ w) ≤ (1 - val Z) * (n (fun y => coweight δ T (G.tensor.sum y w)) + e * (1 - val X))

theorem IsBridge.mono {e e' : ℝ} {m n Θ} {Z : G.Sub} (h : IsBridge δ' δ e m n Θ Z) (le : e ≤ e') :
    IsBridge δ' δ e' m n Θ Z := fun X T hT => (h X T hT).imp fun _ k => ⟨k.1, fun w ρ hw => by
  have := sub_nonneg.2 (val_le_one X)
  have := sub_nonneg.2 (val_le_one Z)
  exact ⟨le_trans (by gcongr) (k.2 w ρ hw).1, (k.2 w ρ hw).2.trans (by gcongr)⟩⟩

structure Bridges (δ' δ : Λ) (ω ε : ℝ) (B A : Set (RealFiltration G.Sub)) : Prop where
  pos : 0 < δ ∧ 0 < δ' ∧ 0 < ω ∧ 0 < ε
  deeper : ∀ u y : RealFiltration G.Sub, pairing δ' u y / size δ' ≤ pairing δ u y / size δ
  bridge : ∃ m n Θ ρ Z, IsMean (near ω ε B) m ∧ IsMean (near ω ε A) n ∧ m mean ≤ n mean + ε * ω ∧
    Θ.IsBounded ρ ∧ val Z < 1 ∧ IsBridge δ' δ (ε * ω / 2) m n Θ Z

structure Moves (δ' δ : Λ) (ω ε : ℝ) (B A : Set (RealFiltration G.Sub)) : Prop where
  pos : 0 < δ ∧ 0 < δ' ∧ 0 < ω ∧ 0 < ε
  le : ∃ m n, IsMean (near ω ε B) m ∧ IsMean (near ω ε A) n ∧ m mean ≤ n mean + ε * ω ∧
    ∀ X T, G.tensor.right X ≤ T → ∀ w ρ, w.IsBounded ρ →
      m (fun y => coweight δ' T (G.tensor.sum y w)) ≤ n (fun y => coweight δ T (G.tensor.sum y w)) + ε * ω * (1 - val X)

theorem Bridges.moves (h : Bridges δ' δ ω ε B A) : Moves δ' δ ω ε B A := by
  obtain ⟨m, n, Θ, -, Z, hm, hn, means, -, lt, bridge⟩ := h.bridge
  refine ⟨h.pos, m, n, hm, hn, means, fun X T le w ρ hw => ?_⟩
  obtain ⟨T', -, k⟩ := bridge X T le
  have := le_of_mul_le_mul_left (((k w ρ hw).1.trans (sub_le_sub_right (h.deeper _ _) _)).trans (k w ρ hw).2)
    (sub_pos.2 lt)
  linarith

theorem Bridges.sum (h : Bridges δ' δ ω ε B A) (h' : Moves δ' δ ω ε' B' A') :
    Moves δ' δ ω (ε + ε') (image2 G.tensor.sum B B') (image2 G.tensor.sum A A') := by
  obtain ⟨m, n, Θ, ρ, Z, hm, hn, means, hΘ, lt, bridge⟩ := h.bridge
  obtain ⟨m', n', hm', hn', means', moves⟩ := h'.le
  obtain ⟨p, p', ω0, ε0⟩ := h.pos
  refine ⟨⟨p, p', ω0, add_pos ε0 h'.pos.2.2.2⟩, _, _, hm.map₂ hm' _ sum_mem_near, hn.map₂ hn' _ sum_mem_near, ?_,
    fun X T le w ρ' hw => ?_⟩
  · simp only [Tensor.mean_sum, G.dim_eq, one_mul, hm.add, hm'.add, hn.add, hn'.add, hm.const, hm'.const, hn.const,
      hn'.const]
    linarith
  obtain ⟨T', le', k⟩ := bridge (G.tensor.right X) ((assoc G).sub T) (by simpa using OrderHomClass.mono (assoc G).sub le)
  have middle := moves (G.tensor.left X ⊔ G.tensor.right Z) ((assoc G).sub ((comm G).sub T'))
    (by simpa [and_comm] using OrderHomClass.mono (assoc G).sub (OrderHomClass.mono (comm G).sub le'))
    (G.tensor.sum w Θ) _ (G.tensor.isBounded_sum hw hΘ)
  have turn y : G.tensor.sum y (G.tensor.sum w Θ) = (assoc G).filt ((comm G).filt (G.tensor.sum Θ (G.tensor.sum y w))) := by
    rw [comm_sum, assoc_sum]
  have back {δ : Λ} (p : 0 < δ) x y : coweight δ ((assoc G).sub T) (G.tensor.sum x (G.tensor.sum y w)) =
      coweight δ T (G.tensor.sum (G.tensor.sum x y) w) := by rw [← assoc_sum, coweight_filt p.le]
  have dims := val_sup_add_val_inf (G.tensor.left X) (G.tensor.right Z)
  have source := hm'.mono fun y hy => (k _ _ (G.tensor.isBounded_sum hy.1 hw)).1
  have target := hn'.mono fun y hy => (k _ _ (G.tensor.isBounded_sum hy.1 hw)).2
  simp only [turn, coweight_filt p.le, coweight_filt p'.le] at middle
  simp only [back p, back p', hm'.const_mul, hn'.const_mul, hm'.sub, hn'.add, hm'.const, hn'.const, Tensor.val_right,
    Tensor.val_left, Tensor.val_inf, G.dim_eq, one_mul, mul_one] at source target dims
  rw [eq_sub_of_add_eq dims] at middle
  refine le_of_mul_le_mul_left ?_ (sub_pos.2 lt)
  linarith

theorem Moves.exists_le (h : Moves δ' δ ω ε B A) (u : RealFiltration G.Sub) :
    ∃ z ∈ B, ∃ x ∈ A, pairing δ' u z / size δ' ≤ pairing δ u x / size δ + 6 * ε * ‖u‖ := by
  obtain ⟨m, n, hm, hn, means, moves⟩ := h.le
  obtain ⟨p, p', ω0, ε0⟩ := h.pos
  have each T : m (fun y => pairing δ' (.indicator T) y / size δ') - m mean ≤
      n (fun y => pairing δ (.indicator T) y / size δ) - n mean + ε * ω := by
    have := moves ⊥ ((G.tensor.leftEmbedding G.dim_eq).sub T) (by simp) 0 0 zero_isBounded
    simp only [Tensor.sum_zero, ← G.tensor.leftEmbedding_filt G.dim_eq, coweight_filt p.le, coweight_filt p'.le] at this
    simpa [coweight, hm.sub, hn.sub] using this
  have R0 : 0 < ε / ω := by positivity
  have := ((IsLovasz.mean hm fun y hy => isLovasz_pairing p' hy.1 R0.le).sub
    (.mean hn fun y hy => isLovasz_pairing p hy.1 R0.le)).le_norm (e := 2 * (ε * ω)) (ε := 2 * ε) (by positivity)
    (by positivity) (le_of_eq (by field_simp; ring)) (fun T => by linarith [each T])
    (fun T => by simp only [pairing_top p, pairing_top p']; linarith [each T, mul_pos ε0 ω0]) u
  obtain ⟨z', ⟨-, z, hz, dz⟩, lez⟩ := hm.exists_le fun y => pairing δ' u y / size δ'
  obtain ⟨x', ⟨-, x, hx, dx⟩, lex⟩ := hn.exists_ge fun y => pairing δ u y / size δ
  exact ⟨z, hz, x, hx, by linarith [pairing_div_le p dx u, pairing_div_le p' (dist_comm z' z ▸ dz) u]⟩

open Registers

variable [Registers G]

theorem Moves.perm (h : Moves δ' δ ω ε B A) (g) : Moves δ' δ ω ε ((G.perm g).filt '' B) ((G.perm g).filt '' A) := by
  obtain ⟨m, n, hm, hn, means, moves⟩ := h.le
  have maps {B} : ∀ x ∈ near ω ε B, (G.perm g).filt x ∈ near ω ε ((G.perm g).filt '' B) :=
    fun x ⟨b, y, hy, d⟩ => ⟨(G.perm g).isBounded_filt b, _, mem_image_of_mem _ hy, by simpa using d⟩
  refine ⟨h.pos, _, _, hm.map _ maps, hn.map _ maps, by simpa using means, fun X T le w ρ hw => ?_⟩
  set k := pushPerm IndexRelabelling.even g
  have right S : (G.perm k).sub (G.tensor.right S) = G.tensor.right S := Ground.Perms.perm_right g S
  have left S : (G.perm k).sub (G.tensor.left S) = G.tensor.left ((G.perm g).sub S) := by
    rw [G.left_eq]; exact congrArg (·.sub S) (Ground.Perms.perm_trans_rename (G := G) IndexRelabelling.even g).symm
  obtain ⟨T, rfl⟩ : ∃ T', (G.perm k).sub T' = T := ⟨k⁻¹ • T, smul_inv_smul k T⟩
  have e y : G.tensor.sum ((G.perm g).filt y) w = (G.perm k).filt (G.tensor.sum y w) := by
    rw [Tensor.sum, Tensor.sum, Embedding.filt_coneAdd]
    congr 1 <;> exact step_injective (funext fun _ => by simp only [Embedding.step_filt, Tensor.step_inl, Tensor.step_inr, left, right])
  simp only [e, coweight_filt h.pos.1.le, coweight_filt h.pos.2.1.le]
  refine moves X T ?_ w ρ hw
  rwa [← right, ← relVal_eq_zero_iff, Embedding.relVal_sub, relVal_eq_zero_iff] at le

variable {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

theorem Bridges.pointSum {B A : Set (Point G Ω)} {B' A' : Set (Point G Ω')}
    (h : Bridges δ' δ ω ε (Point.filt '' B) (Point.filt '' A))
    (h' : Moves δ' δ ω ε' (Point.filt '' B') (Point.filt '' A')) :
    Moves δ' δ ω (ε + ε') (Point.filt '' image2 Point.sum B B') (Point.filt '' image2 Point.sum A A') := by
  have := (h.sum h').perm
  simp only [image_image2, image2_image_left, image2_image_right, Point.filt_sum, tensorAt, Tensor.map_sum] at this ⊢
  exact this _

theorem Moves.exists_pair_le {B A : Set (Point G Ω)} (h : Moves δ' δ ω ε (Point.filt '' B) (Point.filt '' A))
    (u : Point G Ω) : ∃ z ∈ B, ∃ x ∈ A, (G.pairingAt δ').pair u z ≤ (G.pairingAt δ).pair u x + 6 * ε * ‖u‖ := by
  obtain ⟨-, ⟨z, hz, rfl⟩, -, ⟨x, hx, rfl⟩, le⟩ := h.exists_le u.filt
  exact ⟨z, hz, x, hx, by rwa [Ground.pairingAt_pair h.pos.1, Ground.pairingAt_pair h.pos.2.1]⟩

end FontaineMazurTheory.Local.Principle
