import Gln.GaussianModel.SteinbergForms.FactorTheorem.FactorTheorem.Defs
import Gln.GaussianModel.SteinbergForms.Variety.Sections

namespace SteinbergForms.Twin

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset SteinbergForms.Frame

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι : Type} [MulAction G P] [Finite ι] {S : Variety Ω G P} (v : S.Var) {n : ℕ}
  {𝔽 : SubField Ω} {H : Set G} {c ε : ℝ} {t : Width} {B : Ω.Sub ι} {w : Fin n → Width} {ψ : Fin n → Cell G} {T T₀ : Frame Ω G P}

def Solves (T T' : Frame Ω G P) (α : Cell G) (E : Ω.Sub ι) (δ : ℝ) : Prop := ∃ X X', v.const X ∧ v.const X' ∧ exc ⊤ (X ⊔ X') ≤ δ ∧
  X ≤ E ⊔ (T.K v.pt α).pow ι ∧ X' ≤ E ⊔ (T'.K v.pt α).pow ι

variable (𝔽 H c) in
structure Gap (R : Set Site) (B E : Ω.Sub ι) : Prop where
  field : v.field B ∧ v.field E
  on : On Rᶜ B ∧ On Rᶜ E
  mem : ∀ u ∈ H, 𝔽 (v.act u B)
  le : B ≤ E
  gap : 2 * rk E - rk B ≤ Nat.card ι - c

variable (ι 𝔽 H c) in
def HasEquation (w : Width) (α : Cell G) (δ : ℝ) : Prop := ∀ R : Set Site, R.Countable → ∃ B E : Ω.Sub ι, Gap v 𝔽 H c R B E ∧
  ∀ T : Fin 2 → Frame Ω G P, (∀ k, T k ∈ v.frames ∧ (T k).width = w ∧ (T k).space = ⊤ ∧ (T k).sites ⊆ R) → Disjoint (T 0).sites (T 1).sites →
    Solves v (T 0) (T 1) α E δ

variable (ι 𝔽 H c w ψ t) in
def VariesAt : Prop := t.Pos ∧ ∃ B : Ω.Sub ι, v.field B ∧ (∀ u ∈ H, 𝔽 (v.act u B)) ∧ v.NearShape w ψ t (c / 16) B ∧ ∃ g, c ≤ dist B (v.act g B)

theorem act_expr {L : Fin n → Frame Ω G P} {R : Ω.Sub (Fin n × Unit ⊕ ι)} (m : ∀ i, L i ∈ v.frames) (r : v.const R) (ψ g) :
    v.act g (block L ψ v.pt) = block L ψ (g • v.pt) ∧ v.act g (R.relImage (block L ψ v.pt)) = R.relImage (block L ψ (g • v.pt)) := by
  have e : v.act g (block L ψ v.pt) = block L ψ (g • v.pt) := by simp only [block, (v.act g).map_pi fun i => v.field_K (m i) (ψ i), v.act_K g (m _)]
  exact ⟨e, by rw [(v.act g).map_relImage (v.const_le r) (v.field_block m ψ), v.act_const g r, e]⟩

theorem rk_K_sub_rk_D {ψ} {w : Width} {w₀ : ℝ} (f : S.Fits T ψ) (f₀ : S.Fits T₀ ψ) (d : Disjoint T₀.sites T.sites) (top : T₀.space = ⊤)
    (e : T.width = t * w) (e₀ : T₀.width = t * fun _ => w₀) (p : t.Pos) (q : 0 < w₀) (x) :
    rk (T.K x ψ) - rk (T₀.D T ψ) ≤ G.vol (fun i => 1 + 2 * w i * w₀⁻¹) - 1 := by
  have a := S.excess_diagonal_le₃ f₀ f d; have b := S.exc_K f x; have r := T₀.rk_space
  rw [excess_of_ge₂ (T.K_le ..)] at b
  rw [top, top_inf_eq, excess_of_ge₂ (T₀.D_le_right ..)] at a
  rw [top, rk_top, Nat.card_unique, Nat.cast_one] at r
  have l : T₀.unit * G.vol (T₀.width + T.width + S.bound • ψ.peak) ≤ G.vol fun i => 1 + 2 * w i * w₀⁻¹ := by
    refine le_trans ?_ ((congrArg (· * _) r).symm.trans (one_mul _)).le
    rw [mul_assoc, ← G.vol_mul]
    refine mul_le_mul_of_nonneg_left (G.vol_mono (add_nonneg (add_nonneg T₀.width_pos.le T.width_pos.le)
      (smul_nonneg S.bound_pos.le ψ.peak_nonneg)) ((add_le_add le_rfl f.wide).trans fun i => le_of_eq ?_)) T₀.unit_pos.le
    simp only [e, e₀, Pi.add_apply, Pi.mul_apply]; field_simp; ring
  have k : G.vol 1 ≤ G.vol fun i => 1 + 2 * w i * w₀⁻¹ := G.vol_mono zero_le_one fun i =>
    have : 0 < w i := pos_of_mul_pos_right ((e ▸ T.width_pos) i) (p i).le
    le_add_of_nonneg_right (by positivity)
  rw [G.vol_one] at k
  have u : T.unit * ψ.area ≤ 1 := by linarith [rk_le_one T.space, rk_nonneg (T.K x ψ)]
  nlinarith [mul_le_mul_of_nonneg_right l (mul_nonneg T.unit_pos.le ψ.area_nonneg)]

omit [Complete Ω] in
theorem rk_K_lower {ψ : Cell G} {w : Width} (e : T.width = t * w) (p : t.Pos) (x δ) :
    rk (T.K x (t • ψ.lower δ)) - rk (T.K x (t • ψ)) ≤ (ψ.area - (ψ.lower δ).area) / G.vol w := by
  have l := Cell.scale_mono t (ψ.lower_le_self δ); have r := rk_le_one T.space
  rw [T.rk_space, e, G.vol_mul] at r
  grw [← excess_of_ge₂ (T.K_anti x l), T.exc_le x l, Cell.area_scale p, Cell.area_scale p,
    le_div_iff₀ (G.vol_pos fun i => pos_of_mul_pos_right ((e ▸ T.width_pos) i) (p i).le)]
  linarith [mul_le_mul_of_nonneg_right r (sub_nonneg.2 (Cell.area_mono (ψ.lower_le_self δ)))]

variable [IsRich Ω]

theorem rk_sections_sup {L : Fin n → Frame Ω G P} {R : Ω.Sub (Fin n × Unit ⊕ ι)} (m₀ : T₀ ∈ v.frames) (top : T₀.space = ⊤) (m : ∀ i, L i ∈ v.frames)
    (f : ∀ i, S.Fits (L i) (ψ i)) (w : ∀ i, (L i).width ≤ T₀.width) (d : ∀ i, Disjoint T₀.sites (L i).sites) (r : v.const R) (o : On T₀.sitesᶜ R)
    (g : G) {Z} (z : On T₀.sitesᶜ Z) :
    rk (R.relImage (block L ψ (g • v.pt)) ⊔ Z) ≤ rk (R.relImage (T₀.diagonals L ψ) ⊔ Z) + (rk (block L ψ v.pt) - rk (T₀.diagonals L ψ)) := by
  have e K : rk (R.relImage K ⊔ Z) = rk Z + rk (R.comap .inr) - rk ((R ⊓ Z.comap .snd).comap .inr) + rk (K ⊓ R.map .fst) -
      rk (K ⊓ (R ⊓ Z.comap .snd).map .fst) := by
    have a : R.relImage K ⊓ Z = (R ⊓ Z.comap .snd).relImage K := by ext; simp [Lin.Sub.Rel]; grind
    have b : (R ⊓ Z.comap .snd).comap .inl = R.comap .inl := by ext; simpa using fun _ => zero_mem Z
    have c := rk_sup_add_inf (R.relImage K) Z
    simp only [a, GaussianFoundations.rk_relImage, b] at c; linarith
  have k := v.field_block m ψ; have dom : v.const (R.map .fst) := Class.map _ r
  have le : T₀.diagonals L ψ ⊔ R.map .fst ≤ v.Γ T₀ (block L ψ v.pt ⊔ R.map .fst) := by
    refine sup_le (le_trans ?_ (v.Γ_mono _ le_sup_left)) (le_trans ?_ (v.Γ_mono _ le_sup_right))
    · rw [block, v.Γ_pi m₀ fun i => ⟨v.field_K (m i) _, On.compl ((L i).on_K ..) (d i)⟩]
      simp only [diagonals, fun i => v.Γ_K m₀ (m i) (d i) ((f i).of_width_le (v.subset m₀) (w i)) (f i), le_rfl]
    · simp [v.Γ_const m₀ dom (Class.map _ o), top]
  have a := (rk_mono le).trans (v.rk_Γ_le m₀ (Class.sup _ ⟨k, on_compl_block d ..⟩ ⟨v.const_le dom, Class.map _ o⟩))
  have b := S.rk_diagonals_cell f (v.subset m₀) w d (X := (R ⊓ Z.comap .snd).map .fst) (by in_class) (g • v.pt)
  have c := (v.act g).rk_eq (Class.inf _ k (v.const_le dom))
  rw [(v.act g).map_inf k (v.const_le dom), v.act_const g dom, (act_expr v m r ψ g).1] at c
  rw [top, rk_top, Nat.card_unique, Nat.cast_one] at a b
  rw [e, e]
  linarith [rk_sup_add_inf (T₀.diagonals L ψ) (R.map .fst), rk_sup_add_inf (block L ψ v.pt) (R.map .fst)]

variable (ι H w ψ) in
theorem exists_equation (l : v.const ≤ 𝔽) (pc : 0 < c) {δ} (pδ : 0 < δ) : ∀ᶠ w₀ : ℝ in atTop, ∀ᶠ α in G.thin, ∀ t, VariesAt ι v 𝔽 H c t w ψ →
    HasEquation ι v 𝔽 H (c / 8) (t * fun _ => w₀) (t • α) δ := by
  have lower : Tendsto (fun η => ∑ i, ((ψ i).area - ((ψ i).lower η).area) / G.vol (w i)) (𝓝 0) (𝓝 0) := by
    simpa using tendsto_finsetSum univ fun i _ => ((ψ i).tendsto_area_lower.const_sub (ψ i).area).div_const (G.vol (w i))
  obtain ⟨η, pη, lower⟩ := (lower.eventually_le_const (show 0 < c / 16 by positivity)).exists_gt
  filter_upwards [((Continuous.tendsto' (f := fun x : ℝ => ∑ i, (G.vol (fun j => 1 + 2 * w i j * x) - 1)) (by fun_prop) 0 0 (by simp)).comp
    tendsto_inv_atTop_zero).eventually_le_const (half_pos pδ), eventually_gt_atTop 0, eventually_ge_atTop ‖w‖] with w₀ small pos big
  filter_upwards [eventually_all.2 fun i => (ψ i).thin_inGraphs pη] with α gr t ⟨p, B, b, mem, ⟨L, R, h, r, near⟩, g, far⟩ Z z
  wlog off : On Zᶜ B ∧ On Zᶜ R ∧ ∀ i, Disjoint Z (L i).sites generalizing B L R
  · obtain ⟨A, a, ob, or, s⟩ := Site.exists_large ((eventually_on B).and ((eventually_on R).and
      (eventually_all.2 fun i => Site.eventually_subset (L i).countable)))
    obtain ⟨π, d⟩ := Site.exists_disjoint a z
    refine this (perm π B) (v.field.perm_mem π b) (fun u m => (v.act u).map_perm π b ▸ 𝔽.perm_mem π (mem u m)) (fun i => (L i).move π) (perm π R)
      (fun i => ⟨v.move_mem (h i).1 π, (h i).2.1.move π, (h i).2.2⟩) (v.const.perm_mem π r) ?_ ?_
      ⟨On.compl (On.image ob π) d, On.compl (On.image or π) d, fun i => d.mono_right (Set.image_mono (s i))⟩
    · rw [← (perm π).dist_eq] at near; simpa only [block, Hom.map_relImage, Lax.map_pi, move_K] using near
    · rwa [(v.act g).map_perm π b, Emb.dist_eq]
  obtain ⟨ob, or, d⟩ := off
  choose m f wd using h
  have field φ : v.field (R.relImage (block L φ v.pt)) := Class.relImage _ (v.const_le r) (v.field_block m φ)
  have on φ : On Zᶜ (R.relImage (block L φ v.pt)) := Class.relImage _ or (on_compl_block d ..)
  obtain ⟨Y, y, oy, compl⟩ := v.rich.exists_isCompl_off (v.field_le_overfield_const (Class.sup _ (v.act.mem g (field (t • ψ ·))) (field (t • ψ ·)))) z
    (Class.sup _ ((v.act g).on (field _) (on _)) (on _))
  have b' := Class.sup _ b (v.const_le y)
  refine ⟨B ⊔ Y, R.relImage (block L (fun i => t • (ψ i).lower η) v.pt) ⊔ (B ⊔ Y), ⟨⟨b', Class.sup _ (field _) b'⟩,
    ⟨Class.sup _ ob oy, Class.sup _ (on _) (Class.sup _ ob oy)⟩, fun u k => ?_, le_sup_right, ?_⟩, fun T h dis => ?_⟩
  · rw [(v.act u).map_sup b (v.const_le y), v.act_const u y]; exact Class.sup _ (mem u k) (l y)
  · have low : dist (R.relImage (block L (t • ψ ·) v.pt)) (R.relImage (block L (fun i => t • (ψ i).lower η) v.pt)) ≤ c / 16 := by
      grw [dist_relImage, dist_self, zero_add, dist_of_le (a := block L (t • ψ ·) v.pt) (b := block L (fun i => t • (ψ i).lower η) v.pt) fun x k =>
        Lin.Sub.mem_pi.2 fun i => (L i).K_anti _ (Cell.scale_mono t ((ψ i).lower_le_self η)) (Lin.Sub.mem_pi.1 k i), ← lower]
      simp only [block, rk_pi, ← sum_sub_distrib]
      exact sum_le_sum fun i _ => rk_K_lower (wd i) p ..
    have e := field (t • ψ ·)
    generalize R.relImage (block L (t • ψ ·) v.pt) = E at e low near compl
    generalize R.relImage (block L (fun i => t • (ψ i).lower η) v.pt) = E' at low
    have k := rk_sup_add_inf (v.act g E ⊔ E) Y
    rw [compl.sup_eq_top, compl.inf_eq_bot, rk_top, rk_bot] at k
    have x : exc E' (B ⊔ Y) ≤ dist E' B := (excess_mono₃ le_rfl le_sup_left).trans (excess_le_dist₂ ..)
    rw [exc, dist_comm] at x
    linarith [dist_triangle B E E', dist_triangle4 B E (v.act g E) (v.act g B), (v.act g).dist_eq e b, dist_comm E B, dist_comm E (v.act g E),
      dist_eq_rk (v.act g E) E, rk_sup_add_inf (v.act g E) E, (v.act g).rk_eq e, rk_sup_add_inf B Y, rk_nonneg (B ⊓ Y),
      dist_eq_rk B E, rk_mono (le_sup_left (a := B) (b := E)), rk_mono (inf_le_right (a := B) (b := E)), rk_sup_add_inf B E]
  choose m₀ e top sub using h
  replace d k i := (d i).mono_left (sub k)
  have off k {κ : Type} [Finite κ] {X : Ω.Sub κ} (o : On Zᶜ X) : On (T k).sitesᶜ X := On.mono o (Set.compl_subset_compl.2 (sub k))
  have wide k i : (L i).width ≤ (T k).width := by
    rw [wd, e]; exact fun j => mul_le_mul_of_nonneg_left (((w i).le_norm j).trans ((norm_le_pi_norm w i).trans big)) (p j).le
  have f₀ k i := (f i).of_width_le (v.subset (m₀ k)) (wide k i)
  have const k : v.const (R.relImage ((T k).diagonals L (t • ψ ·))) := Class.relImage _ r (Class.pi _ fun i => v.const_D (m₀ k) (m i) (d k i) (f₀ k i) (f i))
  have jets k := ((T k).relImage_diagonals_le (d k) (fun i => (gr i).scale t) (off k or) v.pt).trans (sup_le_sup_right (le_sup_left (b := B ⊔ Y)) _)
  refine ⟨_, _, const 0, Class.sup _ (const 1) y, ?_, jets 0, sup_le (jets 1) (le_sup_of_le_left (le_sup_of_le_right le_sup_right))⟩
  have deficit k : rk (block L (t • ψ ·) v.pt) - rk ((T k).diagonals L (t • ψ ·)) ≤ δ / 2 := by
    simp only [block, diagonals, rk_pi, ← sum_sub_distrib]
    exact (sum_le_sum fun i _ => rk_K_sub_rk_D (f i) (f₀ k i) (d k i) (top k) (wd i) (e k) p pos _).trans small
  have key k := @rk_sections_sup _ _ _ _ _ _ _ _ _ v _ _ _ _ _ _ (m₀ k) (top k) m f (wide k) (d k) r (off k or)
  have first := key 0 1 (Z := R.relImage ((T 1).diagonals L (t • ψ ·)) ⊔ Y)
    (Class.sup _ (Class.relImage _ (off 0 or) (Class.pi _ fun i => On.compl ((T 1).on_D ..) (dis.union_right (d 0 i)))) (off 0 oy))
  have second := key 1 g (off 1 (Class.sup _ (on (t • ψ ·)) oy))
  rw [← (act_expr v m r _ g).2, ← sup_assoc, compl.sup_eq_top, sup_left_comm] at second
  rw [one_smul] at first
  rw [excess_of_ge₂ le_top]
  linarith [deficit 0, deficit 1]

end SteinbergForms.Twin
