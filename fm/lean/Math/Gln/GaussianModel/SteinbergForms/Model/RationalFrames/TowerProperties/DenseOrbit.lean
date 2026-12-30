import Gln.GaussianModel.SteinbergForms.FactorTheorem.Main

namespace SteinbergForms.Twin
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset SteinbergRankThree.CoordinateGeneration.Modules

variable {Ω N : Lin} [Tensor Ω] [Complete Ω] [Sited N] {G : DimGroup} {P : Type} [MulAction G P] {𝔽 : SubField Ω} {H : Set G} {U : Finset G} {c n : ℕ}
  {w : Option (Fin c) × Fin 2 → Fin (n + 1) → Width} {α β ψ : Cell G} {b ε δ : ℝ} {Φ : Form Ω P U c n} {S : Variety Ω G P} {v : S.Var}

theorem Form.excess_K_le_mul_area_of_small (t : Twin N 𝔽 v.field) (o : Φ.Over v.toGround) (m : Φ.Normal) (s : Φ.Serves (· v.pt ≤ ·) w α β ψ b ε)
    (f : S.Fits (Φ.T (none, 0) (.last n)) β) (ne : β ≠ 0)
    (small : ∀ a, exc (t.a (Φ.image a (.last n))) (Φ.ker β t (.last n)) ≤ (∏ k, (Φ.T (none, k) (.last n)).unit * β.area) * δ) :
    b * exc (t.a ((Φ.T (none, 1) (.last n)).K v.pt ψ)) (t.b ((Φ.T (none, 1) (.last n)).K v.pt β)) ≤
      (ε + c * δ) * ((Φ.T (none, 1) (.last n)).unit * β.area) := by
  have sum (A : Finset (Fin c)) : exc (A.sup fun a => t.a (Φ.image a (.last n))) (Φ.ker β t (.last n)) ≤
      #A * ((∏ k, (Φ.T (none, k) (.last n)).unit * β.area) * δ) := by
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

theorem _root_.SteinbergForms.Variety.Ground.HasForms.frequently_orbit [IsRich Ω] (h : v.toGround.HasForms H)
    (big : ∀ V : Set G, IsCompact V → ∃ s, ∀ g ∈ V, ∃ X : Ω.Sub Unit, v.field X ∧ v.act s X ≠ v.act g X) :
    ∃ᶠ x in S.generic, ∃ u ∈ H, u • v.pt = x := fun bad => by
  obtain ⟨C, few⟩ := S.excess_special_le bad
  obtain ⟨c, b, pb, h⟩ := h
  have lim : Tendsto (fun w : ℝ => c * (C / w)) atTop (𝓝 0) := by simpa using ((tendsto_const_nhds (x := C)).div_atTop tendsto_id).const_mul (c : ℝ)
  obtain ⟨w₀, h, small⟩ := (h.and_eventually (lim.eventually_lt_const (half_pos pb))).exists
  obtain ⟨α, ⟨V₀, compact, -, h⟩, few⟩ := (h.and_eventually few).exists
  obtain ⟨V, compact, sub⟩ := exists_compact_superset compact
  obtain ⟨U, u, h⟩ := h V (subset_interior_iff_mem_nhdsSet.1 sub)
  obtain ⟨w₁, p₁, h⟩ := h 1 one_pos
  obtain ⟨s, out⟩ := big V compact
  have free : IsFree (⊤ : Class Ω) := fun _ _ _ _ _ _ _ ⟨_, x, y⟩ => Tensor.rk_tens x y
  let t : Twin Ω v.const v.field := ⟨.id Ω, v.act s, ⊤, ⊤, free, free, fun _ => trivial, fun _ => trivial, v.act_const s⟩
  have apart := layer_zero_le t compact fun g m => by
    obtain ⟨X, x, n⟩ := out g m
    exact (fresh t g).le_of_near free trivial trivial (fun l => n (eq_of_le_of_rk_le l (by rw [(v.act g).rk_eq x, (v.act s).rk_eq x])).symm)
      (Twin.near t le_rfl x g)
  obtain ⟨β, h, apart, ne, supp, peak⟩ := (h.and_eventually (apart.and (Cell.thin_ne_zero.and ((Cell.thin_support S.nhd_mem).and
    (Cell.thin_peak_le (p₁.smul (inv_pos.2 S.bound_pos))))))).exists
  obtain ⟨ψ, inside, h⟩ := h _ (half_pos pb)
  obtain ⟨w', R, r, apart⟩ := (apart ψ inside).and (eventually_wide (S.bound • β.peak) Set.countable_empty)
  obtain ⟨w, own, w0, w1, h⟩ := h w'
  obtain ⟨Φ, o, m, h⟩ := h 1 Width.pos_one
  replace h := o.serves_pt h; specialize m trivial
  simp only [one_mul, Cell.one_scale] at h
  obtain ⟨Z, -, z⟩ := Site.exists_large Φ.eventually_liesOn
  have key := Form.excess_K_le_mul_area_of_small (δ := C / w₀) t o m h
    ⟨v.subset (o.mem ..), supp, ((le_inv_smul_iff_of_pos S.bound_pos).1 peak).trans (w0.trans (h.width ..).ge)⟩ ne fun a => by
      refine le_trans (by simp) ((Form.step t le_rfl o m h z a 0 (Class.top _) (Class.bot _)).trans ?_)
      rw [sup_top_eq, excess_eq_zero₂.2 le_top, zero_add]
      have k := few _ (v.subset (o.mem (some a, 0) (Fin.castSucc 0)))
      rw [h.associatedObject_eq m, h.width, own, Width.least_const, rk_top, Nat.card_unique, Nat.cast_one, mul_one] at k
      refine mul_le_mul_of_nonneg_left ((excess_mono₃ le_rfl (Finset.le_inf fun g i => le_sup_of_le_left (le_sup_of_le_left ?_))).trans k)
        (prod_nonneg fun _ _ => mul_nonneg (Frame.unit_pos _).le β.area_nonneg)
      exact iInf₂_le_of_le (g • v.pt) (fun n => n ⟨g, u i, rfl⟩) (Frame.K_smul ..).le
  have mem := o.mem (none, 1) (.last 1)
  replace w1 := w1.trans (h.width ..).ge
  generalize Φ.T (none, 1) (.last 1) = T at key mem w1
  obtain ⟨g, d⟩ := Site.exists_disjoint T.countable r
  obtain ⟨apart, mem', wide, -⟩ := apart _ (v.move_mem mem g) w1 d.symm
  have size := S.exc_K ⟨v.subset mem', supp, wide⟩ (s • v.pt)
  simp only [layer, Frame.K_zero, t, SitedFieldEmbedding.id_apply, v.act_K s mem, v.act_K s mem'] at apart key
  rw [← (perm g).excess_hom_eq] at key
  simp only [exc, Frame.move_K, Frame.move_unit] at apart key size
  nlinarith [rk_mono apart, mul_pos T.unit_pos (Cell.area_pos.2 ne)]

end SteinbergForms.Twin
