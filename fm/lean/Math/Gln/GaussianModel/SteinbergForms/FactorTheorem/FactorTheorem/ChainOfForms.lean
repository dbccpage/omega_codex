import Gln.GaussianModel.SteinbergForms.FactorTheorem.FactorTheorem.ExtensionStability
import Gln.GaussianModel.SteinbergForms.FactorTheorem.FactorTheorem.BoundedFiltration
import Gln.GaussianModel.SteinbergRankThree.Generation.Modules.FailingTests

noncomputable section

namespace SteinbergForms.Twin

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset SteinbergRankThree.CoordinateGeneration.Modules

variable {Ω N : Lin} [Tensor Ω] [Sited N] {G : DimGroup} {P ι κ : Type} [MulAction G P] [Finite ι] [Finite κ] {𝔽 : SubField Ω} {H : Set G}
  {U : Finset G} {c n : ℕ} {w : Option (Fin c) × Fin 2 → Fin (n + 1) → Width} {α β ψ : Cell G} {b ε δ γ : ℝ} {Φ : Form Ω P U c n} {𝒜 : Class N}

theorem relImage_three (h : IsFree 𝒜) {ρ : N.Sub (ι ⊕ κ)} {X X' V Y} (m : 𝒜 ρ) (i : Indep ρ Y) (x : ρ.relImage X ≤ V) (x' : ρ.relImage X' ≤ V)
    (y : Lin.Sub.pow κ Y ≤ V) : ρ.relImage (ρ.map .fst ⊓ Y.pow ι ⊔ ρ.map .fst ⊓ X' ⊔ X) ≤ V := fun z k => by
  have l : ρ.map .fst ⊓ Y.pow ι ⊔ ρ.map .fst ⊓ X' ≤ ρ.relPreimage V := by
    refine sup_le ?_ fun x m => have ⟨y, r⟩ := mem_map_fst.1 m.1; mem_relPreimage.2 ⟨y, x' (mem_relImage.2 ⟨x, m.2, r⟩), r⟩
    rw [← h.map_inf m i]
    exact Lin.Sub.map_mono _ (le_inf (inf_le_right.trans ((pow_le_comap ..).trans (Lin.Sub.comap_mono _ y))) inf_le_left)
  obtain ⟨_, s, r⟩ := mem_relImage.1 k
  obtain ⟨p, a, q, b, rfl⟩ := Lin.Sub.mem_sup.1 s
  obtain ⟨y, c, s⟩ := mem_relPreimage.1 (l a)
  exact sub_add_cancel z y ▸ add_mem (x (mem_relImage.2 ⟨q, b, add_sub_cancel_left p q ▸ r.sub s⟩)) c

theorem inf_sup_free (h : IsFree 𝒜) {F Y Y' : N.Sub Unit} {S} (f : 𝒜 F) (o : On S F) (y : On Sᶜ Y) (y' : On Sᶜ Y') : F ⊓ (Y ⊔ Y') = F ⊓ Y ⊔ F ⊓ Y' := by
  refine le_antisymm ?_ le_inf_sup
  rw [inf_comm F Y', ← sup_inf_assoc_of_le _ inf_le_left]
  exact le_inf (by simpa only [Lin.Sub.pow_unit] using h.inf_sup f ⟨S, o, y⟩ ⟨S, o, y'⟩) inf_le_left

theorem inf_sup_frames (h : IsFree 𝒜) {F F' K K' L L' Y : N.Sub Unit} {S S'} (f : 𝒜 F) (f' : 𝒜 F') (d : Disjoint S S') (o : On S F) (o' : On S' F')
    (k : On S K) (k' : On S' K') (l : K ≤ F) (l' : K' ≤ F') (a : On (S ∪ S')ᶜ L) (a' : On (S ∪ S')ᶜ L') (y : On (S ∪ S')ᶜ Y) :
    F ⊓ F' ⊓ (K ⊔ K' ⊔ (L ⊔ L' ⊔ Y)) ≤ F ⊓ F' ⊓ Y ⊔ F ⊓ F' ⊓ (K' ⊔ L') ⊔ (K ⊔ L) := by
  have mod {F K : N.Sub Unit} (l : K ≤ F) X : F ⊓ (K ⊔ X) = K ⊔ F ⊓ X := by rw [inf_comm, sup_inf_assoc_of_le _ l, inf_comm]
  have z : On (S ∪ S') (F ⊓ F') := by sites
  conv_lhs => rw [inf_comm F, inf_assoc, sup_assoc K, mod l, inf_sup_free h f o (by sites) (by sites), sup_left_comm,
    mod (inf_le_right.trans l'), inf_sup_free h f' o' (by sites) (by sites), ← inf_assoc, inf_comm F' F,
    inf_sup_free h (𝒜.inf f f') z (Class.sup _ a a') y, inf_sup_free h (𝒜.inf f f') z a a']
  refine sup_le ?_ (sup_le ?_ (sup_le (sup_le ?_ ?_) ?_)) <;> order

namespace Form

theorem Valid.associatedObject_eq (h : Φ.Valid) (m : Φ.Normal) (a k i) : (Φ.T (some a, k) i).space = ⊤ :=
  top_unique ((m _).ge.trans (Finset.sup_le fun _ _ => (h.own ..).le))

theorem Valid.space_eq (h : Φ.Valid) (m : Φ.Normal) (i) : Φ.space i = (Φ.T (none, 0) i).space ⊓ (Φ.T (none, 1) i).space :=
  eq_of_forall_le_iff fun _ => by simp [space, Option.forall, Fin.forall_fin_two, h.associatedObject_eq m]

variable [Complete Ω] {S : Variety Ω G P} {v : S.Var} (t : Twin N 𝔽 v.field)

variable (Φ β) in
def ker (i : Fin (n + 1)) : N.Sub Unit := t.a ((Φ.T (none, 0) i).K v.pt β) ⊔ t.b ((Φ.T (none, 1) i).K v.pt β)

variable (l : v.const ≤ 𝔽) (o : Φ.Over v.toGround) (m : Φ.Normal) (s : Φ.Serves (· v.pt ≤ ·) w α β ψ b ε)

include l o m s

theorem step {R} (r : Φ.LiesOn R) (a) (i : Fin n) {Y Y'} (y : On Rᶜ Y) (y' : On Rᶜ Y') :
    exc (t.a (Φ.image a i.succ)) (Φ.ker β t i.succ ⊔ Y') ≤ exc (t.a (Φ.image a i.castSucc)) (Φ.ker β t i.castSucc ⊔ Y) +
      (∏ k, (Φ.T (none, k) (.last n)).unit * β.area) * exc Y (U.inf fun u => t.a ((Φ.T (some a, 0) i.castSucc).K v.pt (α.about u)) ⊔
        t.b ((Φ.T (some a, 1) i.castSucc).K v.pt (α.about u)) ⊔ Y') := by
  have leak k := excess_eq_zero₂.1 (le_antisymm (s.leak a i k) (exc_nonneg ..))
  have dom := congr(t.a $(s.total a i)); have le := t.a.mono (s.image_le a i.castSucc); have next := t.a.mono (s.image_succ a i)
  simp only [s.unit_eq _ (.last n) i.castSucc, Fin.prod_univ_two]
  generalize i.castSucc = j at *
  have fk k j ψ := v.field_K (o.mem k j) ψ
  have first := t.a.mono (leak 0)
  have second := t.b.mono (Class.relImage _ (v.const_le (o.R a i)) (by in_class)) (fk _ _ _) (leak 1)
  rw [t.b.map_relImage (v.const_le (o.R a i)) (by in_class), t.agree (l (o.R a i)), t.b.map_pi fun _ => Class.sup _ (fk _ _ _) (fk _ _ _)] at second
  simp only [s.space_eq m, Hom.map_relImage, Hom.map_map, Lax.map_pi, Lax.map_pow, Hom.map_sup, Hom.map_inf, t.b.map_sup (fk _ _ _) (fk _ _ _)]
    at first second dom le next
  have c := v.const_space (o.mem (none, 1) j)
  have d := s.sites (j := (none, 0)) (j' := (none, 1)) (by simp) j j
  have own k := (s.sites (j := (none, 0)) (j' := (some a, k)) (by simp) j j).union_left (s.sites (j := (none, 1)) (by simp) j j)
  have ok k ψ := t.a.on ((Φ.T k j).on_K v.pt ψ); have ok' k := on_K t (o.mem k j); have os k := t.a.on (Φ.T k j).on_space
  have off {Y : N.Sub Unit} (y : On Rᶜ Y) := On.mono y (Set.compl_subset_compl.2 (Set.union_subset (r.T (none, 0) j) (r.T (none, 1) j)))
  have q := Class.finsetInf _ (s := U) fun u _ => Class.sup _ (Class.sup _ (On.compl (ok _ (α.about u)) (own 0)) (On.compl (ok' _ (α.about u)) (own 1))) (off y')
  set Q := U.inf fun u => t.a ((Φ.T (some a, 0) j).K v.pt (α.about u)) ⊔ t.b ((Φ.T (some a, 1) j).K v.pt (α.about u)) ⊔ Y'
  trans exc (t.a (Φ.image a j)) (Φ.ker β t j ⊔ Q)
  · have k := relImage_three t.free_a (V := Φ.ker β t i.succ ⊔ Y') (t.mem_a (Φ.R a i)) ⟨R, t.a.on (r.R a i), y'⟩
      (le_sup_of_le_left (le_sup_of_le_left first)) (le_sup_of_le_left (le_sup_of_le_right second)) (by simp)
    refine (excess_mono₃ next ((relImage_mono le_rfl (X := (t.a (Φ.image a j) ⊓ (Φ.ker β t j ⊔ Q)).map (.pull Prod.snd)) ?_).trans k)).trans ?_
    · have pow (X : N.Sub Unit) : X.pow (U × Unit) = .pi fun _ => X := by ext; simp [Unique.forall_iff]
      rw [dom, pow, pow, ← Lin.Sub.pi_inf, ← Lin.Sub.pi_inf, ← Lin.Sub.pi_sup, ← Lin.Sub.pi_sup]
      refine map_le_iff.2 fun x h => Lin.Sub.mem_comap.2 (Lin.Sub.mem_pi.2 fun u => ?_)
      refine inf_sup_frames t.free_a (t.mem_a _) (t.mem_a _) d (os _) (os _) (ok ..) (ok' ..) (t.a.mono (Frame.K_le ..))
        (t.agree (l c) ▸ t.b.mono (fk _ _ _) (v.const_le c) (Frame.K_le ..)) (On.compl (ok ..) (own 0)) (On.compl (ok' ..) (own 1)) (off y') ?_
      convert inf_le_inf le (sup_le_sup_left (Finset.inf_le u.2) _) h using 1 <;> (ext; simp [ker])
    · unfold relImage; grw [excess_map_le₃, excess_inf_right_le, excess_comap_le₄, excess_map_le₃]; simp [GaussianFoundations.excess_eq_rank_sub_rank_inf₂]
  have rank {X} (x : On ((Φ.T (none, 0) j).sites ∪ (Φ.T (none, 1) j).sites)ᶜ X) := exc_inf_pow_eq_mul t.free_a t.free_b (Y := ⊤) (Y' := X) (κ := Unit)
    (t.mem_a _) (t.mem_a _) (t.agree (l c) ▸ t.mem_b (v.const_le c)) (t.mem_b (fk _ _ _))
    (On.indep (Class.prod _ (os _) (ok _ β)) (Class.prod _ (os _) (ok' _ β)) d)
    (On.indep_compl (Class.prod _ (On.inl (Class.prod _ (os _) (ok ..))) (On.inr (Class.prod _ (os _) (ok' ..)))) (Class.prod _ (Class.top _) x))
  simp only [Lin.Sub.pow_unit, inf_top_eq] at rank
  have k := excess_sub_le le (sup_le_sup_left (inf_le_left (a := Y) (b := Q)) (Φ.ker β t j))
  conv_rhs at k => rw [ker, rank (off y), rank (Class.inf _ (off y) q), ← mul_sub, excess_of_ge₂ le_top, excess_of_ge₂ le_top, sub_sub_sub_cancel_left,
    ← GaussianFoundations.excess_eq_rank_sub_rank_inf₂, t.a.excess_hom_eq, ← t.agree (l c), t.b.exc_apply_apply (v.const_le c) (fk _ _ _)]
  have e := mul_le_mul ((Φ.T (none, 0) j).excess_space_le₂ v.pt β) ((Φ.T (none, 1) j).excess_space_le₂ v.pt β) (exc_nonneg ..)
    (mul_nonneg (Frame.unit_pos _).le β.area_nonneg)
  linarith [mul_le_mul_of_nonneg_right e (exc_nonneg Y Q), excess_mono₃ (le_refl (t.a (Φ.image a j))) (sup_le_sup_left (inf_le_right (a := Y) (b := Q)) (Φ.ker β t j))]

variable {w₀ : Width} {k : ℕ} (e : HasEquation ι v 𝔽 H γ w₀ α δ) (own : ∀ a k i, w (some a, k) i = w₀) (h : ↑U ⊆ H) (pγ : 0 < γ) (pk : 0 < k) (nk : n = 3 ^ k)
  (big : #U * (#U * Nat.card ι) ≤ k * δ)

include e own h pγ pk nk big

theorem excess_image_ker_le (a) : γ * exc (t.a (Φ.image a (.last n))) (Φ.ker β t (.last n)) ≤ (∏ k, (Φ.T (none, k) (.last n)).unit * β.area) * (2 * δ) := by
  obtain ⟨Z, z, on⟩ := Site.exists_large Φ.eventually_liesOn
  obtain ⟨B, E, g, sol⟩ := e Z z
  obtain ⟨R, -, r, trial⟩ := Site.exists_large (Φ.eventually_liesOn.and (eventually_all.2 fun i => trial_le t l (o.mem ..) (o.mem ..) z (on.T ..) (on.T ..) g
    (sol (fun k => Φ.T (some a, k) i) (fun k => ⟨o.mem .., (s.width ..).trans (own ..), s.associatedObject_eq m .., on.T _ _⟩) (s.sites (by simp) ..)) h))
  have step := @step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t l o m s _ r a
  have pj : 0 ≤ ∏ k, (Φ.T (none, k) (.last n)).unit * β.area := prod_nonneg fun _ _ => mul_nonneg (Frame.unit_pos _).le β.area_nonneg
  generalize ∏ k, (Φ.T (none, k) (.last n)).unit * β.area = j at *
  obtain ⟨σ, eq⟩ := Fin.val_injective.surjective_comp_right fun (i : Fin (n + 1)) Y => γ * exc (t.a (Φ.image a i)) (Φ.ker β t i ⊔ Y)
  replace eq (i : Fin (n + 1)) Y : σ i Y = γ * exc (t.a (Φ.image a i)) (Φ.ker β t i ⊔ Y) := congr($eq i Y)
  have key := descent (p := fun Y => On Rᶜ Y) (pot := potential t U E) (σ := σ) (r := fun Y => j * δ * rk Y) (K := j * #U) (n := n) (by positivity)
    (fun _ _ => sum_nonneg fun _ _ => exc_nonneg ..) (fun _ => sum_eq_zero fun _ _ => excess_eq_zero₂.2 (inf_le_right.trans le_sup_right))
    (fun i lt Y Y' D y y' le d => by
      rw [show σ (i + 1) Y' = _ from eq (Fin.succ ⟨i, lt⟩) Y', show σ i Y = _ from eq (Fin.castSucc ⟨i, lt⟩) Y]
      have := mul_le_mul_of_nonneg_left (trial (Fin.castSucc ⟨i, lt⟩) Y Y' D y y' le d) pj
      rw [excess_of_ge₂ le] at this
      linarith [mul_le_mul_of_nonneg_left (step ⟨i, lt⟩ y y') pγ.le]) k 0 ⊤ ⊥ (by omega) (Class.top _) (Class.bot _) le_top
  have pot : potential t U E ⊤ ⊥ ≤ #U * Nat.card ι := (sum_le_card_nsmul _ _ (Nat.card ι : ℝ) fun _ _ =>
    (excess_mono₃ le_top bot_le).trans (by simp)).trans (by simp)
  rw [zero_add, ← nk, show σ n ⊥ = _ from eq (.last n) ⊥, show σ 0 ⊤ = _ from eq 0 ⊤, sup_top_eq, sup_bot_eq, excess_eq_zero₂.2 le_top, rk_top, rk_bot,
    Nat.card_unique, Nat.cast_one] at key
  grw [pot, mul_assoc j #U, big] at key
  exact le_of_mul_le_mul_left (by linarith) (Nat.cast_pos.2 pk)

theorem excess_twin_cell_le (f : S.Fits (Φ.T (none, 0) (.last n)) β) (ne : β ≠ 0) :
    b * exc (t.a ((Φ.T (none, 1) (.last n)).K v.pt ψ)) (t.b ((Φ.T (none, 1) (.last n)).K v.pt β)) ≤
      (ε + c * (2 * δ / γ)) * ((Φ.T (none, 1) (.last n)).unit * β.area) := by
  have small a := (le_div_iff₀' pγ).2 (excess_image_ker_le t l o m s e own h pγ pk nk big a)
  have sum (A : Finset (Fin c)) : exc (A.sup fun a => t.a (Φ.image a (.last n))) (Φ.ker β t (.last n)) ≤
      #A * ((∏ k, (Φ.T (none, k) (.last n)).unit * β.area) * (2 * δ) / γ) := by
    induction A using cons_induction with
    | empty => simp [exc]
    | cons a A _ ih => grw [sup_cons, excess_sup_le₂, ih, small, card_cons, Nat.cast_succ]; linarith
  have spill : Φ.spill β ψ v.pt ≤ _ := s.spill
  have d := s.sites (j := (none, 0)) (j' := (none, 1)) (by simp) (.last n) (.last n)
  have b₀ := t.a.on (s.on_B (none, 0) (.last n)); have b₁ := t.a.on (s.on_B (none, 1) (.last n)); have m' := o.mem (none, 1) (.last n)
  replace sum := sum univ
  rw [Form.spill, ← t.a.excess_hom_eq] at spill
  simp only [Form.unit, s.space_eq m, Fin.prod_univ_two, Hom.map_inf, Hom.map_sup, Hom.map_finsetSup, ker, card_univ, Fintype.card_fin] at spill sum
  generalize Φ.T (none, 0) (.last n) = T, Φ.T (none, 1) (.last n) = T', (univ.sup fun a => t.a (Φ.image a (.last n))) = I at *
  have p := mul_pos T.unit_pos (Cell.area_pos.2 ne)
  rw [(On.indep T.on_space T'.on_space d).rk_inf, T.rk_space, T'.rk_space, mul_mul_mul_comm,
    mul_div_cancel_right₀ _ (mul_pos (G.vol_pos T.width_pos) (G.vol_pos T'.width_pos)).ne'] at spill
  have k := t.a.on (T'.on_K v.pt ψ); have k' := on_K t m' β
  have e₁ := t.free_a.excess_mul_right_of_indep (t.mem_a T.space) (t.mem_a (T.K v.pt β)) (On.indep_compl (Class.prod _ (t.a.on T.on_space) (t.a.on (T.on_K ..)))
    (Class.prod _ (Class.inf _ b₀ (On.compl k d)) (On.compl k' d)))
  have e₂ := t.free_a.excess_mul_right_of_indep (t.mem_a Φ.B) (Class.bot _) (On.indep_compl (Class.prod _ k k') (Class.prod _ b₁ (Class.bot _))).symm
  simp only [Lin.Sub.pow_unit, bot_sup_eq, excess_bot₂, t.a.rk_eq, t.a.excess_hom_eq, S.exc_K f] at e₁ e₂
  rw [e₂] at e₁
  rw [show t.a (T'.K v.pt ψ) ⊓ (t.a T.space ⊓ t.a T'.space ⊓ t.a Φ.B) = t.a T.space ⊓ (t.a Φ.B ⊓ t.a (T'.K v.pt ψ)) by
    rw [← inf_eq_left.2 (t.a.mono (T'.K_le v.pt ψ))]; ac_rfl] at spill
  refine (mul_le_mul_of_nonneg_right s.le_rk (exc_nonneg ..)).trans (le_of_mul_le_mul_left ?_ p)
  grw [← e₁, excess_triangle₄ _ (I ⊔ t.a (T.K v.pt β)), spill, excess_sup_le₂, sum, excess_eq_zero₂.2 le_sup_left]
  exact le_of_eq (by ring)

end Form

variable [Complete Ω] [IsRich Ω] {S : Variety Ω G P} {v : S.Var}

variable (N ι) in
theorem exists_lies (h : v.HasForms H) (l : v.const ≤ 𝔽) (w : Fin n → Width) (φ : Fin n → Cell G) (pγ : 0 < γ) (pε : 0 < ε) :
    ∃ V₀, IsCompact V₀ ∧ V₀ ⊆ H.centralizer ∧ ∀ V ∈ 𝓝ˢ V₀, ∃ᶠ β in G.thin, ∃ ψ : Cell G, ψ.supp ⊆ V ∧ ∀ s, VariesAt ι v 𝔽 H γ s w φ →
      ∀ t : Twin N 𝔽 v.field, ∃ᶠ T : Frame Ω G P in wide v, exc (t.a (T.K v.pt (s • ψ))) (t.b (T.K v.pt (s • β))) ≤ ε * (T.unit * (s • β).area) := by
  obtain ⟨c, b, pb, h⟩ := h
  obtain ⟨δ, pδ, small⟩ := exists_pos_mul_lt (half_pos (mul_pos pb pε)) (c * (2 / (γ / 8)))
  obtain ⟨w₀, h, e⟩ := (h.and_eventually (exists_equation ι v H w φ l pγ pδ)).exists
  obtain ⟨α, ⟨V₀, k, z, h⟩, e⟩ := (h.and_eventually e).exists
  refine ⟨V₀, k, z, fun V m => ?_⟩
  obtain ⟨U, u, h⟩ := h V m
  obtain ⟨k, big⟩ := exists_nat_gt (#U * (#U * Nat.card ι) / δ)
  obtain ⟨w₁, p₁, h⟩ := h (3 ^ k) (by positivity)
  refine h.mp ?_
  filter_upwards [Cell.thin_ne_zero, Cell.thin_support S.nhd_mem, Cell.thin_peak_le (p₁.smul (inv_pos.2 S.bound_pos))] with β ne supp peak h
  refine (h _ (half_pos (mul_pos pb pε))).imp fun ψ => .imp_right fun h s var t ⟨w', R, r, bad⟩ => ?_
  have p := var.1
  obtain ⟨w, own, w0, w1, h⟩ := h (w' / s)
  obtain ⟨Φ, o, m, h⟩ := h s p
  have key := Form.excess_twin_cell_le t l o (m trivial) (o.serves_pt h) (e s var) (by simp [own]) u (by positivity)
    (Nat.cast_pos.1 (big.trans_le' (by positivity))) rfl ((div_le_iff₀ pδ).1 big.le) ⟨v.subset (o.mem ..), (β.supp_scale_subset s).trans supp, by
      rw [h.width, Cell.peak_scale p, ← mul_smul_comm]
      exact mul_le_mul_of_nonneg_left (((le_inv_smul_iff_of_pos S.bound_pos).1 peak).trans w0) p.le⟩
    (Cell.peak_pos.1 (Cell.peak_scale p β ▸ p.mul (Cell.peak_pos.2 ne)))
  have wide : w' ≤ (Φ.T (none, 1) (.last _)).width := h.width .. ▸ fun i => (div_le_iff₀' (p i)).1 (w1 i)
  have mem := o.mem (none, 1) (.last _)
  generalize Φ.T (none, 1) (.last _) = T at *
  obtain ⟨g, d⟩ := Site.exists_disjoint T.countable r
  refine bad _ (v.move_mem mem g) wide d.symm ?_
  beta_reduce
  rw [Frame.move_K, Frame.move_K, t.a.map_perm, t.b.map_perm g (v.field_K mem _), Emb.excess_hom_eq, Frame.move_unit]
  refine le_of_mul_le_mul_left (key.trans ?_) pb
  rw [← mul_assoc b]
  exact mul_le_mul_of_nonneg_right (by linear_combination small) (mul_nonneg T.unit_pos.le (Cell.area_nonneg _))

end SteinbergForms.Twin
