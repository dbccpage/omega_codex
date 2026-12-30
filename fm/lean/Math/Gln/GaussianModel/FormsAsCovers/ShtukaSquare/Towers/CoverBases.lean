import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.PointlessCovers

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal
open Grand.Volume (Counter Monos vol)
open Covering
open Toric (points)
open scoped Grand.Volume
variable {K F I J E : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup E] {d : ℕ} {Y : Numbers E d} {U : Ultrafilter J} {Q : Val E → ℝ} {ε : ℝ}

variable (K F Y U) in
structure Bases where
  x : AddChar E F
  fixed (g : 𝔖) (φ : E) : g • x φ = x φ
  grid : J → AddSubgroup E
  mem_grid (φ : E) : ∀ᶠ j in U, φ ∈ grid j
  discrete (j : J) (D : Val E → ℝ) : {φ ∈ grid j | ∀ G : Val E, G φ ≤ D G}.Finite
  base : J → Set F
  finite (j : J) : (base j).Finite
  κ : J → ℕ
  κ_pos (j : J) : 0 < κ j
  stable {Q : Val E → ℝ} : IsPolytope Q → IsStable K U κ (fun j => padOf x (grid j) (base j) Q) (vol Y Q)

abbrev Bases.pad (B : Bases K F Y U) (Q : Val E → ℝ) (j : J) : Set F := padOf B.x (B.grid j) (B.base j) Q
def Bases.Keeps (B : Bases K F Y U) (Q : Val E → ℝ) (ε : ℝ) (N : Set F) : Prop := N.Finite ∧ ∀ᶠ j in U, excess K (B.κ j) (tens N (B.pad Q j)) (od '' B.pad Q j) ≤ ε

variable {𝒰 : Ultrafilter I} {𝓒 : Counter K F 𝒰} {𝓜 : Monos E 𝓒} {c : Covering 𝓜 Y}
theorem graded_union {A A' D S} : c.Graded A D S → c.Graded A' D S → c.Graded (fun n => A n ∪ A' n) D S
  | ⟨_, _, k, B, h, l⟩, ⟨_, _, k', B', h', l'⟩ => ⟨_, inferInstance, Sum.elim k k', Sum.elim B B', Sum.rec h h', fun n => (union_subset_union (l n) (l' n)).trans (by simp [iUnion_sum])⟩

def Covering.Sizes.Preserves (σ : c.Sizes) (φ : c.G →ₒ c.G) : Prop := ∃ (γ : F → F) (f : E → E), (∀ a, φ (emb F c.G a) = emb F c.G (γ a)) ∧ (∀ k, φ (c.x k) = c.x (f k)) ∧
  (∀ k, 𝓜.Mono (-f k) (γ ∘ c.u (-k))) ∧ ∀ δ > 0, ∃ η > 0, ∀ R, σ.Tiny η R → σ.Tiny δ (γ '' R)

variable [Module ℚ E]
theorem exists_any_grid (s : Finset E) : ∃ r, ∃ g : Grid E r, ∀ φ ∈ s, φ ∈ g.group := by
  classical
  let V := span ℚ (s : Set E)
  obtain ⟨g, mem⟩ := exists_grid (E := V) (s.subtype _)
  obtain ⟨π, e⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  replace e (φ : V) : π φ = φ := LinearMap.congr_fun e φ
  refine ⟨Module.finrank ℚ V, ⟨g.group.map V.subtype.toAddMonoidHom, fun D => ((g.finite fun G => D (G.comp π.toAddMonoidHom)).image Subtype.val).subset ?_,
    fun J => (g.box J).image Subtype.val, fun J => (Finset.card_image_of_injective _ Subtype.val_injective).trans (g.card J), by simp [g.zero],
    fun _ _ l => Finset.image_subset_image (g.mono l), ?_, ?_, ?_⟩, fun φ m => ⟨⟨φ, subset_span m⟩, mem _ (by simpa), rfl⟩⟩
  · rintro _ ⟨⟨φ, m, rfl⟩, l⟩; exact ⟨φ, ⟨m, fun G => by simpa [e] using l (G.comp π.toAddMonoidHom)⟩, rfl⟩
  all_goals simp only [Finset.mem_image]
  · rintro a b _ _ ⟨φ, i, rfl⟩ ⟨ψ, j, rfl⟩; exact ⟨_, g.add i j, rfl⟩
  · rintro a _ ⟨φ, i, rfl⟩; exact ⟨_, g.neg i, rfl⟩
  · rintro _ ⟨φ, i, rfl⟩; exact (g.mem i).mono fun _ i => ⟨φ, i, rfl⟩

theorem eventually_net (p : IsPolytope Q) : ∀ᶠ V : Finset E in atTop, ∀ τ > (0 : ℝ), ∃ t : Finset E, ∀ ψ ∈ points Q, ∃ φ ∈ t, φ ∈ points Q ∧ ∀ G : Val E, G (ψ - φ) ≤ τ * ∑ v ∈ V, |G v| := by
  classical
  obtain ⟨s, a, b⟩ := isPolytope_iff.1 p
  refine (eventually_ge_atTop s).mono fun V l τ z => ?_
  let f := Fintype.linearCombination ℚ (Subtype.val : V → E)
  have hull : points Q = f '' convexHull ℚ ((Pi.single · 1) '' {v : V | v.1 ∈ s}) := by
    rw [Toric.points_eq a b, f.image_convexHull, image_image]; congr 1; ext; simpa [f] using @l _
  obtain ⟨v, m, -⟩ := b 0
  obtain ⟨S, e⟩ := (toFinite ((Pi.single · (1 : ℚ)) '' {v : V | v.1 ∈ s} : Set (V → ℚ))).exists_finset_coe
  have ne : S.Nonempty := ⟨_, e.ge ⟨⟨v, l m⟩, m, rfl⟩⟩
  rw [← e, ← Toric.points_eq (s := S) (P := fun G => S.sup' ne G) (fun φ i G => S.le_sup' G i) fun G => (S.exists_mem_eq_sup' ne G).imp fun _ h => ⟨h.1, h.2.symm⟩] at hull
  obtain ⟨t, sub, h⟩ := exists_cover_of (H := fun G : Val (V → ℚ) => ∑ i, |G (Pi.single i 1)|) (fun ψ => ⟨‖ψ‖ + 1, by positivity, fun G => by
    nth_rw 1 [← (Pi.basisFun ℚ _).sum_repr ψ, map_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    grw [Val.map_rat, le_abs_self (_ * G _), abs_mul, ← norm_le_pi_norm ψ i, ← Rat.norm_cast_real, Real.norm_eq_abs]; simp [add_mul]⟩) (fun G => S.sup' ne G) z
  refine ⟨t.image f, ?_⟩
  rw [hull]; rintro _ ⟨ψ, i, rfl⟩
  obtain ⟨φ, j, k⟩ := h ψ i
  exact ⟨f φ, Finset.mem_image_of_mem f j, ⟨φ, sub φ j, rfl⟩, fun G => by simpa [f, V.sum_attach fun v => |G v|] using k (G.comp f.toAddMonoidHom)⟩

set_option maxHeartbeats 800000 in
theorem exists_bases (σ : c.Sizes) : ∃ (J : Type) (U : Ultrafilter J) (B : Bases K c.G Y U), B.x = c.x ∧ (∀ φ, σ.Preserves φ → ∀ δ > 0, ∀ᶠ j in U, σ.Narrow δ (φ '' B.base j)) ∧
    ∀ Q, IsPolytope Q → ∀ ε > 0, ∃ δ > 0, ∀ N, σ.Narrow δ N → B.Keeps Q ε N := by
  classical
  choose rank g mem using exists_any_grid (E := E)
  replace mem φ : ∀ᶠ s in atTop, φ ∈ (g s).group := (eventually_ge_atTop {φ}).mono fun s l => mem s φ (by simpa using l)
  obtain ⟨A, 𝓐, _, H, Z, thin, nonneg, fills, tiny, vols, fine⟩ : ∃ (A : Type) (𝓐 : Filter A) (_ : 𝓐.NeBot) (H : A → Val E → ℝ) (Z : A → I → Finset F), (∀ m, IsPolytope (H m)) ∧ (∀ m G, 0 ≤ H m G) ∧
      (∀ m, 𝓜.Fills (Z m) (points (H m))) ∧ (∀ δ > 0, ∀ᶠ m in 𝓐, ∀ᶠ n in 𝒰, σ.Tiny δ (Z m n)) ∧ (∀ {Q w}, IsPolytope Q → vol Y Q < w → ∀ᶠ m in 𝓐, vol Y (Q + H m) < w) ∧
      ∀ {Q}, IsPolytope Q → ∀ᶠ m in 𝓐, ∀ᶠ s in atTop, ∀ ψ ∈ points Q, ∃ φ ∈ points Q, φ ∈ (g s).group ∧ ψ - φ ∈ points (H m) := by
    have poly (V : Finset E) : IsPolytope fun G : Val E => ∑ v ∈ V, |G v| := by fun_prop
    choose Z fills tiny using fun V => σ.narrow (poly V) fun G => by positivity
    refine ⟨Finset E × ℕ, atTop.curry atTop, ⟨fun e => ?_⟩, _, _, fun m => (poly m.1).smul (by positivity : 0 ≤ ((m.2 : ℚ) + 1)⁻¹),
      fun m G => by rw [Pi.smul_apply, Rat.smul_def]; positivity, fun m => fills m.1 m.2,
      fun δ p => eventually_curry_iff.2 (.of_forall (tiny · δ p)), fun p l => eventually_curry_iff.2 (.of_forall fun V => (tendsto_vol_add Y p (poly V)).eventually_lt_const l),
      fun p => eventually_curry_iff.2 ((eventually_net p).mono fun V h => .of_forall fun m => ?_)⟩
    · simpa only [eventually_curry_iff, eventually_const] using show ∀ᶠ _ : Finset E × ℕ in atTop.curry atTop, False by simp [e]
    obtain ⟨t, h⟩ := h _ (Nat.one_div_pos_of_nat (n := m))
    filter_upwards [t.eventually_all.2 fun φ _ => mem φ] with s i ψ j
    exact (h ψ j).imp fun φ h => ⟨h.2.1, i φ h.1, fun G => by simpa [Rat.smul_def] using h.2.2 G⟩
  obtain ⟨U, key⟩ : ∃ U : Ultrafilter (A × Finset E × ℕ × Term F I), ∀ {p : A × Finset E × ℕ × Term F I → Prop},
      (∀ᶠ m in 𝓐, ∀ᶠ s in atTop, ∀ᶠ J in atTop, ∀ᶠ j in c.𝔏.toFilter, p (m, s, J, j)) → ∀ᶠ j in U.toFilter, p j := by
    let ℱ : Filter (A × Finset E × ℕ × Term F I) := 𝓐.curry (atTop.curry (atTop.curry c.𝔏))
    have : ℱ.NeBot := ⟨fun e => by simpa only [ℱ, eventually_curry_iff, eventually_const] using show ∀ᶠ _ in ℱ, False by simp [e]⟩
    exact ⟨.of ℱ, fun h => Ultrafilter.of_le ℱ h⟩
  have z s J := (g s).card_pos J
  let κ (j : A × Finset E × ℕ × Term F I) := j.2.2.2.κ * ((g j.2.1).box j.2.2.1).card
  have pos j : 0 < κ j := mul_pos (Term.pos _) (mod_cast z ..)
  let T (N : A → Finset E → ℕ → I → Set c.G) (j : A × Finset E × ℕ × Term F I) := tens (N j.1 j.2.1 j.2.2.1 j.2.2.2.n) (emb F c.G '' j.2.2.2.P)
  have upper {Q} (p : IsPolytope Q) (N) (h : ∀ m s, ∃ a, ∀ J, c.Graded (N m s J) (points (Q + H m)) ((g s).box (a + J))) {Λ w : ℝ} (q : 0 < Λ) (l : vol Y Q < w) :
      ∀ᶠ j in U, Λ * excess K (κ j * Λ) (T N j) ∅ ≤ w := key <| (vols p l).mono fun m l => .of_forall fun s => by
    obtain ⟨a, h⟩ := h m s
    obtain ⟨W, f⟩ := c.fill (p.add (thin m))
    filter_upwards [(((g s).tendsto a 0).mul_const _).eventually_lt_const ((one_mul _).trans_lt l)] with J l
    have r := mul_pos (z s J) q
    refine (((c.tendsto_ex (((g s).box J).card * Λ) (N m s J) ⊥).const_mul Λ).eventually_le_const (lt_of_le_of_lt ?_ l)).mono (by simp [T, κ, mul_assoc])
    grw [zero_add, div_mul_eq_mul_div, le_div_iff₀' (z ..), ← c.ex_std_le (p.add (thin m)) f _ r, c.ex_triangle _ (c.std ((g s).box (a + J)) W),
      (h J).ex_le (c.full_std _ (p.add (thin m)) f) r, zero_add, mul_assoc]
  have stable {Q} (p : IsPolytope Q) : IsStable K U κ (T fun m s J => c.pad (g s) J (Z m) Q) (vol Y Q) :=
    isStable_of_rat (fun _ _ => upper p _ fun m s => ((g s).exists_box Q).imp fun _ => graded_pad (thin m) p (fills m).1) fun Λ w q l k =>
      key <| (fine p).mono fun m h => h.mono fun s fine => by
        obtain ⟨a, sub⟩ := (g s).exists_box Q
        obtain ⟨W, f⟩ := c.fill p
        refine eventually_of_add a (((((g s).tendsto a 0).mul_const _).eventually_lt_const ((one_mul _).trans_lt l)).mono fun J l => ?_)
        have r := mul_pos (z s (a + J)) q
        rw [zero_add, div_mul_eq_mul_div, div_lt_iff₀' (z ..)] at l
        refine ((c.tendsto_ex (((g s).box (a + J)).card * Λ) (c.pad (g s) (a + J) (Z m) Q) ⊥).eventually_const_le (k.trans_le ?_)).mono (by simp [T, κ, mul_assoc])
        grw [c.one_le_ex_std p f r l, c.ex_triangle _ (c.pad (g s) (a + J) (Z m) Q), (c.graded_std _ f.1).ex_le (full_pad (thin m) p (fills m) sub fine J) r, zero_add]
  refine ⟨_, U, ⟨c.x, c.scalar, fun j => (g j.2.1).group, fun φ => key (by simpa only [eventually_const] using mem φ), fun _ => Grid.finite _,
    T fun m s J => c.std ((g s).box J) (Z m), fun _ => finite_tens ((c.graded_std _ (fills _).1).finite _) (toFinite _), κ, pos,
    fun p => by simpa only [T, padOf_tens, Covering.pad] using stable p⟩, rfl, fun φ ⟨τ, f, he, hx, mono, small⟩ δ p => key ?_, fun Q p ε q => ?_⟩
  · obtain ⟨γ, e⟩ := exists_assoc
    obtain ⟨η, q, small⟩ := small (δ / 3) (by positivity)
    refine (tiny (η / 3) (by positivity)).mono fun m h => .of_forall fun s => .of_forall fun J =>
      σ.base (Φ := fun n P => σ.Narrow δ (φ '' tens (c.std ((g s).box J) (Z m) n) (emb F c.G '' P))) fun P _ k => ?_
    have mon : c.Monomial (φ '' c.quots ((g s).box J) ·) univ := ⟨(fun k => (f k, τ ∘ c.u (-k))) '' (g s).box J, toFinite _, forall_mem_image.2 fun k _ => ⟨trivial, mono k⟩,
      fun n => by simp only [quots, image_image, map_mul, he, hx, comp_apply, subset_rfl]⟩
    filter_upwards [h, k (η / 3) (by positivity), σ.eventually_narrow mon p] with n h k l
    refine l _ (small _ (σ.tens h k)) γ _ (subset_of_eq ?_)
    rw [← image_comm he, std]; simp only [image_tens]
    rw [tens_eq, tens_eq, tens_eq, tens_eq, image_image2]; exact image2_assoc (by simp [e, mul_assoc])
  obtain ⟨W, f⟩ := c.fill p
  have std (m s a J) : c.Graded (c.std ((g s).box J) W) (points (Q + H m)) ((g s).box (a + J)) :=
    (c.graded_std _ f.1).mono le_rfl (fun φ i G => le_add_of_le_of_nonneg (i G) (nonneg m G)) (Finset.coe_subset.2 ((g s).mono (by omega)))
  have inside {η : ℝ} (e : 0 < η) : ∀ᶠ j in U, excess K (κ j) (T (fun m s J => c.pad (g s) J (Z m) Q) j) (T (fun _ s J => c.std ((g s).box J) W) j) ≤ η := by
    refine eventually_excess_of_dimLe (w := vol Y Q) pos (isStable_of_rat (fun _ _ => upper p _ fun m s => ⟨0, std m s 0⟩) fun Λ w q l k =>
      key <| .of_forall fun m => .of_forall fun s => .of_forall fun J => ?_) (fun Λ q ε e => ?_) (by simpa)
    · exact ((c.tendsto_ex ..).eventually_const_le (k.trans_le (c.one_le_ex_std p f (mul_pos (z s J) q) (mul_lt_mul_of_pos_left l (z s J))))).mono (by simp [T, κ, mul_assoc])
    · simpa only [T, union_tens] using upper p _ (fun m s => ((g s).exists_box Q).imp fun a sub J => graded_union (std m s a J) (graded_pad (thin m) p (fills m).1 sub J))
        q (lt_add_of_pos_right _ e)
  refine (σ.exists_small p f (half_pos (half_pos q))).imp fun δ h => ⟨h.1, fun N ⟨γ, R, fin, sub, tiny⟩ => ?_⟩
  replace tiny := h.2 (fun n => (fun p : E × F => ev (c.u p.1 n) * od p.2) '' R) (fun _ => fin.image _) tiny
  have keeps : ∀ᶠ j in U, excess K (κ j) (tens N (T (fun _ s J => c.std ((g s).box J) W) j)) (od '' T (fun m s J => c.pad (g s) J (Z m) Q) j) ≤ ε / 2 := by
    refine key ((fine p).mono fun m fine => ?_)
    filter_upwards [fine, fin.eventually_all.2 fun p _ => mem p.1] with s fine mem
    obtain ⟨b, sb⟩ := (g s).exists_box Q
    obtain ⟨e, se⟩ := (fin.eventually_all.2 fun p i => (g s).mem (mem p i)).exists
    have lim := (g s).tendsto (e + b) b
    refine eventually_of_add b ((((lim.mul_const (ε / 2 / 2)).add ((lim.sub ((g s).tendsto 0 b)).mul_const (vol Y Q))).eventually_lt_const (u := ε / 2) (by simpa)).mono fun J l => ?_)
    simp only [zero_add J, add_assoc] at l
    have x := c.ex_narrow (s := (g s).box (e + (b + J))) p f fin (c.graded_std ((g s).box (b + J)) f.1)
      (fun p i => (add_subset_add_right (by simpa using se p i)).trans ((g s).add_subset ..)) (Finset.card_pos.1 (Nat.cast_pos.1 (z s _))) tiny
    have inner : (g s).box J ⊆ (g s).box (e + (b + J)) := (g s).mono (by omega)
    have ratio := (one_le_div (z s (b + J))).2 (Nat.cast_le.2 (Finset.card_le_card ((g s).mono (by omega : b + J ≤ e + (b + J)))))
    generalize (g s).box (e + (b + J)) = S at l x inner ratio
    refine ((c.tendsto_ex ((g s).box (b + J)).card (fun n => tens (od '' ((fun p => c.x p.1 * emb F c.G p.2) '' R)) (c.std ((g s).box (b + J)) W n))
      fun n => tens 1 (c.pad (g s) (b + J) (Z m) Q n)).eventually_le_const (lt_of_le_of_lt ?_ l)).mono fun j => le_trans ?_
    · refine (c.ex_triangle _ (fun n => tens 1 (c.std S W n)) _).trans (add_le_add ?_ ?_)
      · grw [c.ex_le_mul ratio, mul_div_cancel₀ _ (z ..).ne', x]
      rw [← sub_div, div_mul_eq_mul_div, le_div_iff₀' (z ..), ← Finset.cast_card_sdiff inner]
      exact c.ex_boundary p f (full_pad (thin m) p (fills m) sb fine J).one_tens (z ..)
    obtain ⟨γ', e⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.odd (fin.image fun p => c.x p.1 * emb F c.G p.2).countable
    simp only [T, κ, Nat.cast_mul]
    grw [← excess_tens_copy γ, sub, excess_assoc, one_tens, image_congr (f := od) e, excess_tens_copy]
  lift N to Finset c.G using ((fin.image _).subset sub).of_finite_image (MulAction.injective γ).injOn
  obtain ⟨η, e, small⟩ := exists_pos_mul_lt (half_pos q) N.card
  refine ⟨N.finite_toSet, (keeps.and (inside e)).mono fun j ⟨a, b⟩ => ?_⟩
  obtain ⟨_, sb⟩ := (g j.2.1).exists_box Q
  rw [← excess_image_oddEmbedding (finite_tens ((graded_pad (thin _) p (fills _).1 sb _).finite _) (toFinite _)) (finite_tens ((c.graded_std _ f.1).finite _) (toFinite _))] at b
  simp only [Bases.pad, T, padOf_tens]
  refine (excess_triangle ..).trans ((add_le_add ?_ a).trans (add_halves ε).le)
  rw [tens_eq (N : Set c.G), tens_eq (N : Set c.G), ← iUnion_image_left]
  refine (excess_biUnion N ..).trans ((Finset.sum_le_card_nsmul _ _ η fun s m => le_trans ?_ ((excess_lmul (ev s) ..).trans b)).trans (by simpa using small.le))
  rw [image_image, image_image]; exact excess_mono le_rfl subset_rfl (image_subset_image2_right (f := fun s t => ev s * od t) m)

end FormsAsCovers.Blur.True
