import Gln.GaussianModel.RankTwo.Square.Division.Multiplication
import Gln.GaussianModel.RankTwo.Square.Division.Basic
import Gln.GaussianModel.RankTwo.Square.Kernels.Basic

noncomputable section
namespace RankTwoForms.Heights.Thick
open GaussianFoundations GaussianFoundations.Integers Lin.Sub Filter Topology Square
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ) {α a b φ : Posn → ℝ} {δ ε : ℝ} {X X' Y N : L.Sub Unit}

def diagonals : Filter (Posn → ℝ) := comap (· ∘ posFlow.out) Q.curve.square.thin

instance : (diagonals Q).NeBot := NeBot.comap_of_surj inferInstance fun α => ⟨α ∘ posFlow.of, funext fun z => congrArg α (posFlow.of_out z)⟩

structure IsDiagonal (δ : ℝ) (α : Posn → ℝ) : Prop extends Thin δ α where
  tame : Q.Tame α
  adj_eq : adj α = α
  small : mass α ≤ δ
  E_le : Q.E α ≤ δ * mass α

theorem eventually_isDiagonal (p : 0 < δ) : ∀ᶠ α in diagonals Q, IsDiagonal Q δ α := by
  filter_upwards [(Q.curve.square.eventually_diagonal p).comap _, (Q.curve.square.eventually_mass_le p).comap _] with α d m
  refine ⟨⟨isProfile_comp_out.1 d.1.1, by simpa using d.mass_pos, fun σ => d.1.2 (posFlow.of σ), fun {σ} n => ?_⟩, d.fin,
    posFlow.homeomorph.surjective.injective_comp_right (adj_comp_out.trans d.adj), by simpa using m, by simpa [E] using d.E_le⟩
  exact (dist_zero_right σ).symm.trans_le (d.1.3 (σ := posFlow.of σ) n)

theorem diagonals_le : diagonals Q ≤ thin := hasBasis_thin.ge_iff.2 fun _ p => (eventually_isDiagonal Q p).mono fun _ => IsDiagonal.toThin

variable {Q} {F G : Q.Factor}

theorem IsDiagonal.symm (h : IsDiagonal Q δ α) (d : Disjoint F.sites G.sites) : F.D G α = G.D F α := by rw [Factor.D_symm d h.tame.isOpen, h.adj_eq]

theorem IsDiagonal.rk_box (h : IsDiagonal Q δ α) (d : Disjoint F.sites G.sites) (p : Profile a) (q : Profile b) (x : mass a + mass α ≤ F.width)
    (y : mass b + mass α ≤ G.width) : F.width * G.width * rk (F.K a ⊓ G.K b) = (F.width - mass a) * (G.width - mass b) ∧
    F.width * G.width * exc (F.K a ⊓ G.K b) (F.D G α) - mass α * (F.width - mass a + (G.width - mass b)) ∈ Set.Icc (-δ * mass α) (δ * mass α) := by
  have pos := h.pos
  refine ⟨by rw [← F.rk_K p (by linarith), ← G.rk_K q (by linarith), (On.indep (F.on_K a) (G.on_K b) d).rk_inf]; ring, ?_⟩
  have : F.width * G.width * exc (F.K a ⊓ F.T F.width ⊓ (G.K b ⊓ G.T G.width)) (F.D G α) - _ ∈ Set.Icc 0 (Q.E α) :=
    Multiply.exc_box_sub_mem_Icc (v := F.width) (v' := G.width) d le_rfl le_rfl p.raw q.raw h.tame (by simp [← mass_adj, h.adj_eq]) (by simpa) (by simpa)
  simp only [Factor.T_width, inf_top_eq, mass_comp_out] at this
  constructor <;> nlinarith [this.1, this.2, h.E_le, h.small]

def Below (F G : Q.Factor) (X Y : L.Sub Unit) : Prop := ∀ ε > 0, ∀ᶠ α in diagonals Q, F.width * G.width * exc X (Y ⊔ F.D G α) ≤ ε * mass α

theorem Below.of_le (l : X ≤ Y) : Below F G X Y := fun ε e => (eventually_isDiagonal Q e).mono fun α h => by
  rw [excess_eq_zero₂.2 (le_sup_of_le_left l), mul_zero]; exact (mul_pos e h.pos).le

theorem Below.add {Y' N'} (h : Below F G X Y) (k : Below F G X' Y') (l : ∀ D, exc N (N' ⊔ D) ≤ exc X (Y ⊔ D) + exc X' (Y' ⊔ D)) : Below F G N N' := by
  intro ε e
  filter_upwards [h _ (half_pos e), k _ (half_pos e)] with α h k
  have := F.width_pos; have := G.width_pos
  grw [l]; linarith

theorem Below.trans (h : Below F G X N) (k : Below F G N Y) : Below F G X Y :=
  h.add k fun D => by grw [excess_triangle₄ X (N ⊔ D), excess_sup_le₂ N, excess_eq_zero₂.2 (le_sup_right (b := D)), add_zero]

theorem Below.sup (h : Below F G X Y) (k : Below F G X' Y) : Below F G (X ⊔ X') Y := h.add k fun _ => excess_sup_le₂ ..

variable (d : Disjoint F.sites G.sites)
include d

theorem Below.swap (h : Below F G X Y) : Below G F X Y := fun ε e => by
  filter_upwards [h ε e, eventually_isDiagonal Q e] with α h t
  rwa [← t.symm d, mul_comm G.width]

variable (p : Profile a) (q : Profile b) (r : Profile φ) (x : mass a + mass φ < F.width)
include p q r x

theorem below_move (y : mass b + mass φ < G.width) : Below F G (F.K (a + φ) ⊓ G.K b) (F.K a ⊓ G.K (b + φ)) := fun ε e => by
  filter_upwards [(Multiply.below_move (v := F.width) (v' := G.width) d le_rfl le_rfl p.raw q.raw r.raw (by simpa [Rules.mass_add p.raw r.raw])
    (by simpa [Rules.mass_add q.raw r.raw]) ε e).comap (fun α : Posn → ℝ => α ∘ posFlow.out)] with α
    (h : F.width * G.width * exc (F.K (a + φ) ⊓ F.T _ ⊓ (G.K b ⊓ G.T _)) (F.K a ⊓ F.T _ ⊓ (G.K (b + φ) ⊓ G.T _) ⊔ F.D G α) ≤ _)
  simpa using h

theorem below_unit {ρ} (u : Profile ρ) (off : φ ⊓ ρ = 0) (y : mass b + mass ρ < G.width) :
    Below F G (F.K a ⊓ G.K b) (F.K a ⊓ G.K (b + ρ) ⊔ F.K (a + φ) ⊓ G.K b) := by
  obtain ⟨n, pos, small⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (mass ρ)).eventually_lt_const (sub_pos.2 x))).exists
  suffices ∀ k ≤ n, Below F G (F.K a ⊓ G.K b) (F.K a ⊓ G.K (b + (k / n : ℝ) • ρ) ⊔ F.K (a + φ) ⊓ G.K b) by simpa [pos.ne'] using this n le_rfl
  intro k l
  induction k with
  | zero => exact .of_le (by simp)
  | succ k ih =>
    refine (ih (by omega)).trans (.sup ?_ (.of_le le_sup_right))
    have s : Profile ((1 / n : ℝ) • ρ) := by profile
    have t : Profile ((k / n : ℝ) • ρ) := by profile
    have off : φ ⊓ (1 / n : ℝ) • ρ = 0 := funext fun σ => by
      obtain ⟨h, -⟩ | ⟨h, -⟩ := min_eq_iff.1 (congrFun off σ)
      · exact (min_eq_left (h.trans_le (s.1 σ))).trans h
      · simp [h, r.1 σ]
    have m : mass ((1 / n : ℝ) • ρ) = mass ρ / n := by simp; ring
    have e := F.K_inf (p.add r) (p.add s) (by rw [← add_sup, sup_eq_add off, mass_add p (r.add s), mass_add r s]; linarith)
    rw [← add_inf, off, add_zero] at e
    nth_rw 1 [e, (On.indep (F.on_K _) (G.on_K _) d).sup_inf (On.indep (F.on_K _) (G.on_K _) d)]
    refine .sup (.of_le (le_sup_of_le_right (inf_le_inf_left _ (G.K_add_le_left q t))))
      ((below_move d p (q.add t) s (by linarith [r.mass_nonneg]) ?_).trans (.of_le (by simp [add_div, add_smul, add_assoc])))
    have : ((k + 1) / n : ℝ) ≤ 1 := div_le_one_of_le₀ (mod_cast l) (by simp)
    have n := u.mass_nonneg
    rw [mass_add q t, m, mass_smul]; linear_combination y + mass ρ * this

theorem Below.layer_embeds_in_product_layer (h : Below F G Y (F.K (a + φ) ⊓ G.K b)) (y : mass b < G.width) (e : 0 < ε) : ∀ᶠ α in diagonals Q, ∃ ψ, Profile ψ ∧ b ≤ ψ ∧
    G.width * rk (G.K ψ) = mass α ∧ exc (F.K a ⊓ G.K ψ ⊓ (Y ⊔ F.D G α)) (F.K (a + φ)) ≤ ε * mass α := by
  have n := mul_pos F.width_pos G.width_pos
  obtain ⟨η, pos, η₁, η₂, η₃⟩ := ((eventually_le_nhds (sub_pos.2 x)).and ((eventually_le_nhds (sub_pos.2 y)).and
    (eventually_le_nhds (by positivity : 0 < F.width * G.width * ε / 7)))).exists_gt
  obtain ⟨ρ, u, m, off⟩ := exists_avoiding (s := {()}) (fun _ _ => r) (sub_nonneg.2 η₂)
  filter_upwards [eventually_isDiagonal Q pos, h η pos, below_unit d p q r x u (off () (by simp)) (by linarith) η pos] with α t h unit
  have small := t.small; have pα := t.pos; have := r.mass_nonneg
  obtain ⟨ρ', u', m', -⟩ := exists_avoiding (s := {()}) (fun _ _ => r) (sub_nonneg.2 small)
  have m₁ := mass_add p r; have m₂ : mass (b + ρ) = G.width - η := by linarith [mass_add q u]
  have m₃ : mass (b + ρ + ρ') = G.width - mass α := by linarith [mass_add (q.add u) u']
  have w := (q.add u).add u'
  refine ⟨_, w, fun σ => by dsimp; linarith [u.1 σ, u'.1 σ], by rw [G.rk_K w] <;> linarith, le_of_mul_le_mul_left ?_ n⟩
  have b₀ := (t.rk_box d p q (by linarith) (by linarith)).2.1
  have b₁ := (t.rk_box d (p.add r) q (by linarith) (by linarith)).2.2
  have b₂ := (t.rk_box d p (q.add u) (by linarith) (by linarith)).2.2
  obtain ⟨r₀, b₃, -⟩ := t.rk_box d p w (by linarith) (by linarith)
  have r₁ := (t.rk_box d (p.add r) w (by linarith) (by linarith)).1
  have l₁ := F.K_add_le_left p r; have l₂ := G.K_add_le_left q u; have l₃ := G.K_add_le_left (q.add u) u'
  have key {B B₁ B' X X₁ K D : L.Sub Unit} (l : X ≤ B') (k : X₁ ≤ X ⊓ B₁ ⊓ K) : exc (X ⊓ (Y ⊔ D)) K + exc B D + exc X D + rk X₁ ≤
      exc Y (B₁ ⊔ D) + exc B (B' ⊔ B₁ ⊔ D) + exc B' D + exc B₁ D + rk X := by
    clear * - l k
    have h₁ : exc (X ⊓ (Y ⊔ D)) K ≤ exc Y (B₁ ⊔ D) + exc (X ⊓ (B₁ ⊔ D)) X₁ := by
      grw [excess_triangle₄ _ (X ⊓ (B₁ ⊔ D)) K, excess_inf_inf, excess_self₃, excess_sup_le₂ Y, excess_eq_zero₂.2 (le_sup_right (b := D)), zero_add, add_zero]
      gcongr; order
    have h₂ := excess_sup_right_le B (B' ⊔ B₁ ⊔ D) D
    have h₃ := excess_sup_right_le (B' ⊔ D) (X ⊔ D) B₁
    rw [excess_of_ge₂ (show X₁ ≤ _ by order)] at h₁
    rw [sup_right_idem] at h₂
    rw [excess_of_ge₂ (sup_le_sup_right l D), sup_right_comm, sup_right_comm X, sup_assoc X] at h₃
    simp only [exc.eq_1 _ D]
    linarith [rk_le_rk_add_excess (B ⊔ D) (B' ⊔ B₁ ⊔ D), rk_le_rk_add_excess (B' ⊔ B₁ ⊔ D) (X ⊔ (B₁ ⊔ D)), rk_sup_add_inf X (B₁ ⊔ D)]
  have := @key (F.K a ⊓ G.K b) (F.K (a + φ) ⊓ G.K b) _ _ (F.K (a + φ) ⊓ G.K (b + ρ + ρ')) (F.K (a + φ)) (F.D G α) (inf_le_inf_left (F.K a) l₃)
    (by clear * - l₁ l₂ l₃; order)
  simp only [m₁, m₂, m₃] at b₁ b₂ b₃ r₀ r₁
  linarith [mul_le_mul_of_nonneg_left this n.le, mul_pos pα pα, mul_le_mul_of_nonneg_right η₃ pα.le]

end RankTwoForms.Heights.Thick
