import Gln.GaussianModel.RankTwo.Planes.States.SeparatingSubspace
import Gln.GaussianModel.RankTwo.Planes.States.RegularRepresentative
import Gln.GaussianModel.RankTwo.Points.Separation.Defs
import Gln.GaussianModel.RankTwo.Planes.NeutralAutomorphism
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.MergingSites

noncomputable section
namespace RankTwoForms.Planes.States
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Letters Sheets Points Points.Separate Lin.Sub Filter Topology
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Y : Rules W} {g : G}

theorem rk_inf_map {K K' : Lin} [Ranked K] [Ranked K'] {ι κ : Type} [Finite ι] [Finite κ] (φ : Spec K K') {A B R : K.Sub ι} {f : Mat ι κ}
    (a : A ≤ R) (b : B ≤ R) (h : rk ((φ R).map f) = rk R) : rk (φ (A.map f) ⊓ φ (B.map f)) = rk (φ A ⊓ φ B) := by
  have k {U} (l : U ≤ φ R) : rk (U.map f) = rk U := by
    linarith [rk_exact f U, rk_exact f (φ R), φ.rk_eq R, rk_mono (inf_le_inf_right (ker f) l), rk_nonneg (U ⊓ ker f)]
  have e {A} (l : A ≤ R) : φ (A.map f) = (φ A).map f := φ.map_map_of_rk f (by rw [k (φ.mono l), φ.rk_eq]; exact rk_map_le ..)
  rw [e a, e b]
  have := k (sup_le (φ.mono a) (φ.mono b)); rw [Lin.Sub.map_sup] at this
  linarith [k (φ.mono a), k (φ.mono b), rk_sup_add_inf (φ A) (φ B), rk_sup_add_inf ((φ A).map f) ((φ B).map f)]

section
variable [Sheaves L] [Places L] (F : Far W)

theorem fibre_turn {Θ : L.Sub (Unit ⊕ Unit)} (n : Neutral Θ) (k : IsPacking Θ) (A B : F.I → L.Sub Unit) [HasLim A] [HasLim B] :
    rk (fibre F (fun i => turnEmb k (A i)) ⊓ fibre F fun i => turnEmb k (B i)) = rk (fibre F A ⊓ fibre F B) := by
  have a := rk_exact .fst Θ
  have b := rk_exact .snd Θ
  simp only [k.functional, k.injective, rk_bot] at a b
  have top : Θ.map .fst = ⊤ := rk_eq_card.1 (by rw [k.target, rk_top] at b; linarith)
  let R := ulim F.𝒰 fun _ => Θ
  have h (f : Mat _ Unit) (e : rk (Θ.map f) = rk Θ) := rk_inf_map F.limit.redPoint.toSpec (f := f) (inf_le_right (a := (ulim F.𝒰 A).comap .fst) (b := R))
    (inf_le_right (a := (ulim F.𝒰 B).comap .fst)) ((F.limit.rk_map_red_const (trivialOn F) (.of_forall fun _ => n) f).trans (by
      change rk ((udiag F.𝒰 L Θ).map f) = rk (udiag F.𝒰 L Θ); rwa [← (udiag F.𝒰 L).map_map, (udiag F.𝒰 L).rk_eq, (udiag F.𝒰 L).rk_eq]))
  have e (X : Lin.Sub _ Unit) : (X.comap .fst ⊓ R).map .fst = X := by
    rw [inf_comm, Lin.Sub.map_inf_comap, ← ultralimit_map₂]; simp only [top]; simp
  have := (h .snd (by linarith)).trans (h .fst (by linarith)).symm
  simp only [turnEmb_apply, turn_eq_relImage, fibre, ValuedLimit.lim, ultralimit_relImage]
  rwa [e, e] at this

instance {I : Type} (Q : I → Problem) : HasLim fun i => Y.val (Q i) := .of_on Y.countable fun _ => Y.on _

def Test.turned (t : Test W Y.val g) {Θ : L.Sub (Unit ⊕ Unit)} (n : Neutral Θ) (k : IsPacking Θ) : Test W (fun P => turnEmb k (Y.val P)) g :=
  { t with
    X := turnEmb k t.X
    high o := (t.high o).mono fun F _ _ l => l.trans (fibre_turn F n k ..).ge
    low o := (t.low o).mono fun F _ _ => (fibre_turn F n k ..).trans_le }

theorem Test.tells [HasCopies L] (t : Test W Y.val g) : Tells Y t.X t.B (t.B * g) := by
  refine ⟨t.r, 1, t.lo, t.hi, t.one_le, t.lt, fun P P' f f' => ?_⟩
  obtain ⟨_, u⟩ := t.usual.exists
  obtain ⟨⟨θ, o, f⟩, θ', o', f'⟩ := And.intro (f _ t.pos) (f' _ t.pos)
  refine ((t.high o).frequently (Q := P) (Q' := P') (t.low o') ?_ ?_).mono fun F h => by simpa only [Often, overlap, share, Set.mem_Ici, Set.mem_Iic] using h
  · filter_upwards [u θ o, usual_fst.eventually f] with x g f a e using ⟨_, g.2, by rw [← e]; exact f a⟩
  · filter_upwards [u θ' o', usual_fst.eventually f'] with x g f a e using ⟨_, g.2, by rw [← e]; exact f a⟩

end
variable [HasCopies L]

theorem Sure.dist {𝒬 𝒬' X} {lo hi c : ℝ} (high : Sure W 𝒬 fun F Q => hi ≤ share Y.val X F Q) (low : Sure W 𝒬' fun F Q => share Y.val X F Q ≤ lo)
    (l : c < hi - lo) : ∀ᶠ p in cofinite, ∀ Q Q', 𝒬 p Q → 𝒬' p Q' → c ≤ dist (Y.val Q) (Y.val Q') := high.eventually low fun F Q Q' a b n => by
  have k := (ValuedField.red.dist_le ..).trans (F.limit.dist_lim_le (n.mono fun _ => le_of_not_ge))
  simp only [share, rk_inf_eq_dist] at a b
  linarith [le_of_abs_le (abs_rk_sub_le (fibre F fun i => Y.val (Q i)) (fibre F fun i => Y.val (Q' i))),
    dist_triangle_left (fibre F fun i => Y.val (Q' i)) (fibre F fun _ => X) (fibre F fun i => Y.val (Q i))]

theorem Test.differs (t : Test W Y.val g) : ∃ c > 0, ∀ ξ > 0, ∃ (B : G) (s : Leg), level B = level t.B ∧ ((1 : Leg) : ℝ) ≤ s ∧ Y.ex ⟨B, s, 1, 0⟩ ≤ ξ ∧
    Y.ex ⟨t.B * g * t.B⁻¹ * B, s, 1, 0⟩ ≤ ξ ∧ c ≤ dist (Y.val ⟨B, s, 1, 0⟩) (Y.val ⟨t.B * g * t.B⁻¹ * B, s, 1, 0⟩) := by
  obtain ⟨h, o, a, b⟩ := ((Lines.eventually_mul_le 3 t.pos).and (Lines.eventually_mul_le (3 * size (t.B * g * t.B⁻¹) ^ 2) t.pos)).exists_gt
  obtain ⟨c, p, l⟩ := exists_between (sub_pos.2 t.lt)
  have apart := (t.high o).dist (t.low o) l
  obtain ⟨ζ, z, good⟩ : ∃ ζ : ℕ, (ζ : Adele).2 = 0 ∧ ∀ᶠ x in States.usual, t.Good h x.1 ζ ∧ t.Good h x.1 x.2 :=
    let ⟨x, u⟩ := ((tendsto_id.const_mul_atTop' natLevel_pos).eventually t.usual).exists; ⟨natLevel * x, by simp, u h o⟩
  refine ⟨c, p, fun ξ e => ?_⟩
  obtain ⟨_, principal, ⟨good, -⟩, apart, far⟩ := (usual_principal.and_eventually (good.and (usual_fst.eventually (apart.and
    (exists_far Y.coordinate (t.B * upper (ζ : Adele)) (t.B * g * t.B⁻¹) (Leg.coe_one ▸ t.one_le) o e))))).exists
  obtain ⟨B, s, e, l, k, x, y⟩ := far principal
  replace k := k.congr (Near.upper_nat t.one_le ζ).symm .refl
  rw [zero_add] at k
  exact ⟨B, s, by rw [e, map_mul, level_upper z, mul_one], l, x, y, apart _ _ ⟨ζ, good, k.mono (by linarith)⟩
    ⟨ζ, good, by simpa only [Problem.translate_mk, inv_mul_cancel_right] using (k.translate (t.B * g * t.B⁻¹)).mono (h' := t.t) (by linarith)⟩⟩

variable (W) in
theorem exists_faithful [SymmetricWordsExist] [Alphabets] (marks : Letters.HasMarks L) (site : Site) : ∃ Y : Rules W, Y.Faithful ∧ Y.sites = {site} := by
  obtain ⟨H, alien, max⟩ := exists_finite_meeting_proper_oversemigroups
  have : Countable Fld := Finsupp.Countable.of_moduleFinite (R := ℚ)
  obtain ⟨x, irr⟩ := (((Set.countable_range toArch).union (Set.countable_range (toArch · * Leg.mu⁻¹.root.1))).dense_compl ℝ).nonempty
  let S := insert (upper (x, 0) : G) ((·⁻¹) '' H ∪ (fun k => slide (0, k)) '' {0}ᶜ)
  obtain ⟨d, A, a, c, p, X, Λ⟩ := Lines.exists_pairs W marks S.toFinite <| by
    rintro _ (rfl | ⟨g, m, rfl⟩ | ⟨k, n, rfl⟩)
    exacts [.inl ⟨⟨0, 1, (irr <| .inl ·)⟩, 0, 0, fun ⟨y, e⟩ => irr (.inr ⟨y, by simp [e, mul_entry, mul_assoc, ← Prod.fst_mul]⟩)⟩,
      (alien g m).inv, .inr ⟨fun e => n (by simpa using congr(($e 1 0).2)), by simp [Fin.forall_fin_two]⟩]
  obtain ⟨ρ, f⟩ := SymmetricWordsExist.out W X.T X.countable.1 X.countable.2 X.disjoint
  obtain ⟨f⟩ := f (State d) (Stage d) A c p
  obtain ⟨Z, e⟩ := exists_count f
  obtain ⟨I, _, D, dense⟩ := Z.rules.exists_dense
  obtain ⟨Θ, n, -, k, one⟩ := exists_merge D Set.countable_empty (Set.notMem_empty site)
  let Y := Z.rules.turned n k (Set.countable_singleton site) fun P => turnEmb_apply (X := Z.rules.val P) k ▸ closure_minimal
    (Set.range_subset_iff.2 fun i => by simpa [turnEmb_apply] using one i) ((On.closed {site} Unit).preimage (turnEmb k).continuous) (dense P)
  have t [Sheaves L] [Places L] (g) (m : g ∈ S) : Test W Y.val g :=
    .turned (Y := Z.rules) (show Test W Z.val g from e ▸ (nonempty_test (Λ ρ g m).some p a f).some) n k
  refine ⟨Y, ⟨(t _ (.inl rfl)).differs.imp fun _ h => ⟨h.1, fun ξ e => let ⟨B, s, _, h⟩ := h.2 ξ e; ⟨B, _, s, 1, h⟩⟩, fun k n => ?_, @fun _ _ => ⟨H, fun g m => ?_, max⟩⟩, rfl⟩
  · replace t := t (slide (0, k)) (.inr (.inr ⟨k, n, rfl⟩))
    refine t.differs.imp fun _ h => ⟨h.1, fun ξ e => let ⟨B, s, e, h⟩ := h.2 ξ e; ⟨B, s, 1, ?_⟩⟩
    obtain ⟨u, rfl⟩ := mul_left_surjective t.B B
    replace e i j : (u i j).2 = (1 : Matrix _ _ ModN) i j := congr($(show level u = 1 by simpa using e).1 i j)
    have : slide (0, k) * u = u * slide (0, k) := by entries [Prod.ext_iff, e]
    simpa only [mul_assoc, inv_mul_cancel_left, this] using h
  · replace t := t g⁻¹ (.inr (.inl ⟨g, m, rfl⟩))
    exact ⟨t.X, t.B * g⁻¹, by simpa using t.tells⟩

end RankTwoForms.Planes.States
