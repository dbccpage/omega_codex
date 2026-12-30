import Gln.GaussianModel.RankTwo.Leaf.Tube.Schwarz

noncomputable section
namespace RankTwoForms.Leaf.Tube
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Lattices ValuedField
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} (V : Place 𝓛.toFunctions K) (X : Marked 𝓛) (g : G)
  {m n : ℕ} {ε : ℝ}

def jetAt (m : ℕ) (θ : Angle) : F.Sub (Fin m) := (X.jets g m θ).reindex (Equiv.prodPUnit _)

theorem jet_lower (m) (φ : Adele) : X.jet (g * slide φ) m = jetAt X g m φ := by simp [Marked.jet, jetAt, X.jets_lower]

@[simp] theorem jet_lower_int (m) (a : FldInt) : X.jet (g * slide (a : Adele)) m = X.jet g m := by rw [jet_lower, Angle.coe_int]; rfl

theorem rk_jetAt (m θ) : rk (jetAt X g m θ) = m - m * X.r g := by
  have := X.free g m θ m (by simp)
  rw [Line.jetRank, show 𝒜.zeros m 0 m = ⊥ from rk_eq_zero.1 (by simp [rk_zeros])] at this
  simp [exc] at this; simp [jetAt, ← this]

theorem rk_jet (m) : rk (X.jet g m) = m - m * X.r g := rk_jetAt X g m 0

@[fun_prop] theorem continuous_jet (m) : Continuous (X.jet · m) := (Lin.Sub.continuous_comap _).comp (X.continuous_jets m)

theorem onMap_mulBy (m n) : V.emb.onMap (𝒜.mulBy m n 0 0) = V.polys.oper (Fin m) (Fin n) fun _ p => p :=
  Lin.Map.graph_injective (by simpa [Width.root] using V.models.mulBy m n 0 0)

theorem oper_incl {T} (h : IsOper Adm T) (l : m ≤ n) (x) :
    V.polys.oper (Fin n) (Fin m) T (V.polys.oper (Fin m) (Fin n) (fun _ p => p) x) = V.polys.oper (Fin m) (Fin m) T x := by
  rw [Acts.oper_oper_cut _ h .id, ← Acts.oper_congr_cut _ h (.of_forall fun i p d => ?_)]
  rw [cut_eq_self (p := p) (d.trans_le (by gcongr; simpa))]

theorem len_incl_le {α : Qbar} (a : V.abs α ≤ 1) (e : ε ∈ Set.Icc (0 : ℝ) m) (l : m ≤ n) {A : K.Sub Unit} (o : On 𝒜.sitesᶜ A) (J : K.Sub (Fin n)) (s) :
    len (lat ((V.polys.oper (Fin m) (Fin n) fun _ p => p).preimage J)) (ball s ⊔ sub (V.emb (𝒜.zeros m α ε) ⊔ A.pow _)) ≤
      len (lat J) (ball s ⊔ sub (V.emb (𝒜.zeros n α ε) ⊔ A.pow _)) := by
  have q := IsMonic.root (Q := .N τ) (.adm α) e.1
  have b {m n T} (h : IsOper (Order V 0) T) (s) : (sub.onMap (V.polys.oper (Fin m) (Fin n) T)).image (ball s) ≤ ball s := by
    have : (sub.onMap (V.polys.oper (Fin m) (Fin n) T)).image (ball 0) ≤ ball 0 :=
      Lin.Map.image_le_iff.2 fun _ x => Lin.Map.mem_preimage.2 (oper_mem_ball V h.block x)
    rw [Lin.Map.image, ← Hom.map_graph] at this ⊢
    simpa [-Hom.map_graph, -twist_le_twist_iff] using twist_le_twist (le_refl s) this
  set r := V.polys.oper (Fin n) (Fin m) fun i p => p %ₘ (Width.N τ).root α ε i
  have z : r.image (V.emb (𝒜.zeros n α ε) ⊔ A.pow _) ≤ A.pow _ := by
    refine Lin.Map.image_le_iff.2 (sup_le (fun x h => ?_) fun x h => Lin.Map.mem_preimage.2 (Acts.oper_mem _ q.rem (V.polys.stable (V.models.sites ▸ o)) h))
    rw [V.models.zeros, Acts.kernel_eq _ (.adm _) e.1] at h
    have := V.polys.oper_rem (κ' := Fin m) q.rem q x
    rw [show V.polys.rem _ _ x = 0 by simpa using h.2] at this
    simp only [(Polynomial.modByMonic_eq_self_iff (q.monic _)).2 (Polynomial.degree_modByMonic_lt _ (q.monic _)), map_zero] at this
    exact Lin.Map.mem_preimage.2 (this ▸ zero_mem _)
  refine le_trans ?_ (len_relImage_le (sub.onMap r).graph (lat J) (ball s ⊔ _))
  refine le_trans ?_ (len_sup_right _ _ (sub (V.emb (𝒜.zeros m α ε))) (Within.rfl.relImage (by within)))
  refine len_mono (le_sup_of_map (f := r.comp (V.polys.oper (Fin m) (Fin n) fun _ p => p)) (fun x => ?_) fun x h => ?_)
    (sup_le ?_ (le_sup_of_le_right (by gcongr; exact le_sup_left))) ((Within.rfl.relImage (by within)).sup_sup .rfl)
  · have := oper_mem_kernel V (v' := m) (α := α) (IsOper.id.sub q.rem) e.1 (fun i p d =>
      ⟨(Polynomial.degree_sub_le ..).trans_lt (max_lt d (Polynomial.degree_modByMonic_le_left.trans_lt d)), by simp [Polynomial.modByMonic_eq_sub_mul_div]⟩) x
    rw [Acts.oper_sub _ .id q.rem] at this; simpa [r, oper_incl V q.rem l] using this
  · refine Lin.Map.mem_image.2 ⟨_, ⟨?_, b .id 0 (Lin.Map.mem_image.2 ⟨x, h.2, rfl⟩)⟩, by simp⟩
    simpa using h.1
  · rw [← Lin.Map.image, Lin.Map.image_sup, ← Hom.map_image]
    exact sup_le_sup (b (IsMonic.root (powers V a) e.1).rem s) (sub_le_sub_iff_le.2 (le_sup_of_le_right z))

variable {V} {O : Origin V}

theorem short_incl_le (e : 0 < ε) (u : ε ≤ m) (l : m ≤ n) {o o' : ℝ} (p : 0 ≤ o) (h : o ≤ o') (θ) :
    O.short (withPolys 𝒜 m ε (X.fn g)) ((𝒜.mulBy m n 0 0).preimage (jetAt X g n θ)) o θ ≤ O.short (𝒜.times n ε (X.fn g)) (X.jets g n θ) o' θ := by
  refine Weight.mono _ (fun t => div_le_div_of_nonneg_right ?_ t.cast_nonneg) (.of_mem (length_div_mem O _ (fn_withPolys (X.fn_fn g) m e) p θ))
    (.of_mem (length_div_mem O _ (fn_times (𝓛.poly n e) (X.fn_fn g)) (p.trans h) θ))
  refine (V.length_mono _ _ (M' := ball (o' * t)) le_rfl (by gcongr) θ).trans (le_of_tendsto_of_tendsto (V.tendsto_length ..) (V.tendsto_length ..) ?_)
  filter_upwards [(O.over t).eventually (V.eventually_abs_eq 0 t)] with z a
  rw [← len_reindex (Equiv.prodPUnit (Fin n)) _ _ (by within)]
  convert len_incl_le V (α := z.2) (by rw [sub_zero] at a; rw [a, ← V.radius_zero, V.radius_le_radius]; simp) ⟨e.le, u⟩ l
    (V.emb.on (On.compl (X.on_fn g (z + (θ, 0))) X.disjoint)) (V.emb (jetAt X g n θ)) (o' * t) using 2
  · simp [onMap_mulBy]
  · simp [withPolys]
  · simp [jetAt]
  · rw [reindex_sup]; simp [Line.times, reindex_times]

theorem exists_relations (l : O.Linked) (n : 1 ≤ m) (k : ℕ) : ∃ Y : Angle → F.Sub (Fin m), Continuous Y ∧ (∀ θ, On (𝒜.sites ∪ X.sites) (Y θ)) ∧
    (∀ θ, exc (jetAt X g m θ) (Y θ) ≤ k * X.r g) ∧
    ∀ η > 0, ∃ (j : ℕ) (ε : ℝ), 0 < ε ∧ ε ≤ 1 ∧ j * ε = m ∧ ∀ θ, O.short (withPolys 𝒜 m ε (X.fn g)) (Y θ) (m + k - 1) θ ≤ η * ε := by
  have u := m.le_add_right k
  refine ⟨fun θ => (𝒜.mulBy m (m + k) 0 0).preimage (jetAt X g _ θ),
    (Lin.Map.continuous_preimage _).comp ((Lin.Sub.continuous_comap _).comp (𝓛.jets_continuous (X.isJets g) _)), fun θ => ?_, fun θ => ?_, fun η e => ?_⟩
  · have : On V.polys.sites (V.polys.oper (Fin m) (Fin (m + k)) fun _ p => p).graph := on_oper V.polys .id
    rw [← onMap_mulBy, ← Hom.map_graph, V.models.sites] at this
    exact Class.HasMap.preimage (On.inl (V.emb.on_iff.1 this)) (Class.reindex _ (X.on_jets ..))
  · have i : (𝒜.mulBy (m + k) m 0 0).comp (𝒜.mulBy m (m + k) 0 0) = 1 := V.emb.onMap_injective (by ext1 x; simp [onMap_mulBy, oper_incl V .id u])
    suffices (𝒜.mulBy m (m + k) 0 0).preimage (jetAt X g _ θ) ≤ jetAt X g m θ by
      grw [excess_of_ge₂ this, Lin.Map.rk_preimage, rk_jetAt, le_top (a := Lin.Map.range _)]; simp [exc, rk_jetAt]; linarith
    intro x h
    have := 𝓛.jets_stable (X.isJets g) u 0 0 θ _ (Lin.Sub.mem_comap.1 (Lin.Map.mem_preimage.1 h))
    replace i := congr($i x)
    simp at i this; simpa [i, jetAt, Function.comp_def] using this
  have t : Tendsto (fun j : ℕ => (m / j : ℚ)) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_natCast_atTop_atTop.const_div_atTop _, (eventually_gt_atTop 0).mono fun j p => Set.mem_Ioi.2 (by positivity)⟩
  obtain ⟨j, h, b⟩ := ((t.eventually (l.jets X g (m + k) η e)).and (eventually_ge_atTop m)).exists
  have : 0 < j := n.trans b
  have c : (m / j : ℝ) ≤ 1 := div_le_one_of_le₀ (mod_cast b) j.cast_nonneg
  have o : (1 : ℝ) ≤ m := mod_cast n
  push_cast at h
  exact ⟨j, m / j, by positivity, c, by field_simp, fun θ =>
    (short_incl_le X g (by positivity) (c.trans o) u (by linarith [k.cast_nonneg (α := ℝ)]) (by linarith) θ).trans (h θ)⟩

end RankTwoForms.Leaf.Tube
