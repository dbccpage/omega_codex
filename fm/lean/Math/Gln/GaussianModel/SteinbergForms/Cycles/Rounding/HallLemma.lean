import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.CastelnuovoMumford

noncomputable section

namespace SteinbergForms.Round
open CategoryTheory Cx Filter Topology Theory Set
open scoped NNReal

variable {σ : Type} {𝔅 : Bundles σ} {F Q X Y A B A' B' : Cx 𝔅} {w : ℝ} {N : ℝ≥0}

theorem Cx.add_tensor (f g : F ⟶ Q) (x : A ⟶ B) : (f + g) ⊡ x = f ⊡ x + g ⊡ x := by ext1; simp [add_kron]

namespace Theory
variable (K : Theory 𝔅)

theorem desc_le₁ (f : X ⟶ F) (g : Y ⟶ F) (x : A ⟶ B) : K.ρ (desc f g ⊡ x) ≤ K.ρ (f ⊡ x) + K.ρ (g ⊡ x) := by
  rw [show desc f g = desc (𝟙 _) 0 ≫ f + desc 0 (𝟙 _) ≫ g by ext1; blocks []]; grw [add_tensor, add_le, le_right₁, le_right₁]

theorem first_order {b : X ⟶ F} {c : F ⟶ Q} (e : Exact b c) (x : A ⟶ B) (x' : A' ⟶ B') (y : A ⟶ B') {Z} {κ : B' ⟶ Z} (n : K.ρ (𝟙 F ⊡ (x' ≫ κ)) = 0)
    (m : K.ρ (c ⊡ lift (desc x 0) (desc y x')) ≤ K.ρ (c ⊡ x) + K.ρ (c ⊡ x')) {v : Y ⟶ F ⊠ A} (z : K.ρ (v ≫ c ⊡ x) = 0) :
    K.ρ (v ≫ 𝟙 F ⊡ (y ≫ κ)) ≤ K.ρ (b ⊡ κ) := by
  have h := K.frobenius (desc (v ≫ 𝟙 F ⊡ lift (𝟙 _) 0) (𝟙 F ⊡ lift 0 (𝟙 _))) (c ⊡ lift (desc x 0) (desc y x')) (𝟙 Q ⊡ desc (𝟙 _) 0)
  have k := K.le_left (desc (v ≫ 𝟙 F ⊡ lift (𝟙 _) 0) (𝟙 F ⊡ lift 0 (𝟙 _)) ≫ c ⊡ lift (desc x 0) (desc y x')) (𝟙 Q ⊡ desc 0 (𝟙 _))
  have s := K.snake (e.tensor B') (lift 0 (𝟙 _)) (desc (v ≫ 𝟙 F ⊡ y) (𝟙 F ⊡ x')) (𝟙 F ⊡ κ)
  have l := K.le_right (lift (𝟙 _) 0) (desc (v ≫ 𝟙 F ⊡ y) (𝟙 F ⊡ x') ≫ 𝟙 F ⊡ κ)
  have u := K.desc_le (v ≫ c ⊡ x) (0 : F ⊠ A' ⟶ _)
  have o := K.le_right₂ c (lift (𝟙 _) 0) (desc x (0 : A' ⟶ _))
  simp [desc_comp] at h k s l u o; linarith

theorem kernel_le {b : X ⟶ F} {c : F ⟶ Q} (e : Exact b c) {s t : Sec 𝔅 w N} (m : ∀ r : Sec 𝔅 w N, K.rank c r ≤ K.rank c s)
    (m' : ∀ r : Sec 𝔅 w N, K.rank c r ≤ K.rank c t) {v : Y ⟶ F ⊠ s.A} (z : K.ρ (v ≫ c ⊡ s.x) = 0) (p : s.A ⟶ 𝔅.unit) (y : 𝔅.unit ⟶ t.B) :
    K.ρ ((v ≫ 𝟙 F ⊡ p) ⊡ (y ≫ toMappingCone t.x)) ≤ K.ρ (b ⊡ toMappingCone t.x) := by
  have a {G A B : Cx 𝔅} (f : F ⟶ G) (x : s.A ⟶ A) (y : 𝔅.unit ⟶ B) :
      K.ρ ((moveMap α (v ⊡ 𝟙 _) ≫ (Cx.assoc ..).map) ≫ f ⊡ (x ⊡ y)) = K.ρ ((v ≫ f ⊡ x) ⊡ y) := by
    rw [Category.assoc, assoc_comm, ← Category.assoc, comp_iso, ← moveMap_comp]; simp
  have u {F G A B : Cx 𝔅} (f : F ⟶ G) (x : A ⟶ B) : K.ρ (f ⊡ (𝟙 𝔅.unit ⊡ x)) = K.ρ (f ⊡ x) := by rw [assoc, right_comm, unit]
  have pure {A B : Cx 𝔅} {w} (a : A.Pure w 0) (b : B.Pure w 0) : (A.sum B).Pure w 0 := ⟨Sum.rec a.width b.width, Sum.rec a.deg b.deg⟩
  have l := m ⟨lift (desc (s.x ⊡ 𝟙 𝔅.unit) 0) (desc (p ⊡ y) (𝟙 _ ⊡ t.x)), pure (s.source.tensor pure_unit) (pure_unit.tensor t.source),
    pure (s.target.tensor pure_unit) (pure_unit.tensor t.target), by simp [s.ratio, t.ratio, add_mul]⟩
  have := K.first_order e (s.x ⊡ 𝟙 𝔅.unit) (𝟙 𝔅.unit ⊡ t.x) (p ⊡ y) (κ := 𝟙 _ ⊡ toMappingCone t.x) (by simpa [u] using K.null₂ _ (exact_cokernel₂ _).null)
    (by rw [rank, div_le_iff₀' (by positivity)] at l; rw [u, assoc, unit, ρ_sec, ρ_sec, (m t).antisymm (m' s)]; simpa [add_mul] using l)
    ((a ..).trans (by simpa))
  rwa [tensor_comp, a, Category.comp_id, u] at this

theorem exists_back (v : X ⟶ F ⊠ 𝔅.unit) (c : F ⟶ Q) :
    ∃ p : Part F, (∀ {A B : Cx 𝔅} (y : A ⟶ B), K.ρ (p.b ⊡ y) ≤ K.ρ (v ⊡ y)) ∧ K.ρ (p.b ≫ c) = K.ρ (v ≫ c ⊡ 𝟙 _) := by
  obtain ⟨g, a, b, e⟩ := (F.eventually_undoes.and (Q.eventually_undoes.and (eventually_mat (mat c)))).exists
  refine ⟨⟨moveMap g v ≫ a.like.map⟩, fun y => by grw [le_left₁, move_tensor], ?_⟩
  rw [Category.assoc, a.like.comm b.like (moveMap g (c ⊡ 𝟙 _)) c (by simp [e]), ← Category.assoc, comp_iso, ← moveMap_comp, move]

theorem eventually_best (c : F ⟶ Q) {p q : ℕ} [NeZero p] (h : (q : ℝ≥0) = p * N) :
    ∀ᶠ x : Grid 𝔅 w in generic, ∀ t : Sec 𝔅 w N, K.rank c t ≤ K.rank c (x.corner p q h) := by
  have (r : ℚ) : ∀ᶠ x : Grid 𝔅 w in generic, (∃ t : Sec 𝔅 w N, r < K.rank c t) → r ≤ K.rank c (x.corner p q h) :=
    eventually_imp_distrib_left.2 fun ⟨t, l⟩ => t.eventually_generic_beats.mono fun x b => l.le.trans (b p q h K c)
  exact (eventually_countable_forall.2 this).mono fun x k t => le_of_forall_rat_lt_imp_le fun r l => k r ⟨t, l⟩

theorem corank_le {b : X ⟶ F} {c : F ⟶ Q} (e : Exact b c) (s : Sec 𝔅 w N) (z : K.ρ (b ⊡ toMappingCone s.x) ≤ 0) : K.corank b s ≤ K.nullity c s := s.cancel <| by
  have h := K.snake (e.tensor s.B) (𝟙 F ⊡ s.x) (𝟙 _) (𝟙 F ⊡ toMappingCone s.x)
  have g := K.ghost (e.tensor s.A) (𝟙 _) (𝟙 F ⊡ s.x)
  have m := K.mid_of_exact (𝟙 F) (𝟙 F) (exact_cokernel₂ s.x)
  have x := K.exact (e.tensor s.B)
  simp [K.null₂ _ (exact_cokernel₂ _).null, ρ_sec, ρ_source, ρ_target] at h g m x
  unfold corank nullity; linarith

end Theory

variable [𝔅.Perfect] {K : Theory 𝔅} [K.Tame] {Γ : ℝ≥0 → Set (Theory 𝔅)}

theorem hall (mono : Monotone Γ) (low : ∀ β, ∀ j > 0, ∀ t ≥ 0, (K.tw 0 (-β.toReal)).tw j t ∈ Γ β)
    (spans : ∀ F, ∀ ε > 0, ∃ p : Part F, p ∈ strict Γ (fun _ => univ) ∧ K.ρ (toMappingCone p.b) ≤ ε) (F : Cx 𝔅) (pos : 0 ≤ w) {a b : ℕ} [NeZero a]
    (h : (b : ℝ≥0) = a * N) : ∃ S : Set (Part F), Closed S ∧ (S ⊆ strict Γ fun _ => S) ∧ (∃ s : Sec 𝔅 w N, ∀ t ≥ 0, Slow S (K.tw 0 t) s) ∧
      ∀ ε > 0, ∀ᶠ p in along S, ∃ s : Sec 𝔅 w N, K.nullity (toMappingCone p.b) s ≤ ε := by
  let T : Set (Part F) := {p | ∀ y : 𝔅.unit ⟶ free (𝔅.O fun _ => w) (Fin a) 0, ∀ᶠ x : Grid 𝔅 w in generic, K.ρ (p.b ⊡ (y ≫ toMappingCone (x.corner a b h).x)) ≤ 0}
  have cT : Closed T := ⟨by simp [T], fun k l y => by filter_upwards [k y, l y] with x k l; grw [desc_le₁]; linarith⟩
  let S := strict Γ fun _ => T
  have c : Closed S := closed_strict mono antitone_const fun _ => cT
  have := c.neBot
  have gen {p} (m : p ∈ S) {t u} (l : 0 ≤ t) (v : 0 ≤ u) : ∃ N, ∃ y : Sec 𝔅 u N, ∀ ε > 0, ∃ q ∈ S, q ∈ T ∧ p ≤ q ∧ (K.tw 0 t).corank q.b y ≤ ε := by
    obtain ⟨β, z, m⟩ := m
    have := (cT.core (Γ := Γ β)).neBot
    obtain ⟨N, y, k⟩ := (cT.core (Γ := Γ β)).exists_slow (K := K.tw 0 t) (β := β) (fun j i r e => by
      convert (kills_core (low β j i _ (add_nonneg l e))).bound using 1; simp; congr 1; ring) z v
    exact ⟨N, y, fun ε e => ((along_ge m).and (k ε e)).exists.imp fun _ k => ⟨⟨β, z, k.1.1⟩, core_subset k.1.1, k.1.2, k.2⟩⟩
  have inside {p} (m : p ∈ S) : ∀ᶠ x : Grid 𝔅 w in generic, K.ρ (p.b ⊡ toMappingCone (x.corner a b h).x) ≤ 0 := by
    suffices ∀ r : ℚ, ∀ᶠ x : Grid 𝔅 w in generic, (0 : ℝ) < r → K.ρ (p.b ⊡ toMappingCone (x.corner a b h).x) ≤ r from
      (eventually_countable_forall.2 this).mono fun _ => le_of_forall_lt_rat_imp_le
    refine fun r => eventually_imp_distrib_left.2 fun z => ?_
    obtain ⟨M, y, k⟩ := gen m le_rfl pos
    obtain ⟨ε, z, l⟩ := exists_pos_mul_lt z (a * Fintype.card y.B.ι : ℝ)
    obtain ⟨q, -, m, ⟨f, e⟩, k⟩ := k ε z
    obtain ⟨i, π, s⟩ := (pure_free _ (Fin a) 0).exists_sum y.target
    obtain ⟨j, π', t⟩ := y.source.exists_sum pure_unit
    filter_upwards [eventually_all.2 fun n => eventually_all.2 fun o => m (π' o ≫ y.x ≫ π n)] with x m
    have (n : _) : K.ρ (q.b ⊡ ((i n ≫ π n) ≫ toMappingCone (x.corner a b h).x)) ≤ Fintype.card y.B.ι * ε := by
      have u : K.ρ (q.b ⊡ (𝟙 _ ≫ y.x ≫ π n ≫ toMappingCone (x.corner a b h).x)) ≤ 0 := by
        grw [← t, Preadditive.sum_comp, Cx.tensor_sum, K.sum_le]
        exact Finset.sum_nonpos fun o _ => by grw [Category.assoc, le_right₂]; simpa using m n o
      have v := K.frobenius (𝟙 _ ⊡ y.x) (q.b ⊡ 𝟙 _) (𝟙 _ ⊡ (π n ≫ toMappingCone (x.corner a b h).x))
      simp [ρ_sec, ρ_target] at u v
      grw [Category.assoc, le_right₂, ← k, tw_zero, corank]; linarith
    grw [← e, le_right₁, ← Category.id_comp (toMappingCone _), ← s, Preadditive.sum_comp, Cx.tensor_sum, K.sum_le, Finset.sum_le_sum fun n _ => this n, ← l]
    simp [mul_assoc]
  have fast {ε} (z : 0 < ε) : ∀ᶠ p in along S, ∃ s : Sec 𝔅 w N, K.nullity (toMappingCone p.b) s ≤ ε ∧ K.corank p.b s ≤ ε := by
    obtain ⟨θ, z, l⟩ := exists_pos_mul_lt z (N : ℝ)
    filter_upwards [c.largest K (half_pos z)] with p ⟨m, top⟩
    obtain ⟨x, best, o⟩ := ((K.eventually_best (toMappingCone p.b) h).and (inside m)).exists
    suffices k : K.nullity (toMappingCone p.b) (x.corner a b h) ≤ ε from ⟨_, k, (K.corank_le (exact_cokernel₂ _) _ o).trans k⟩
    clear o; generalize x.corner a b h = s at best
    obtain ⟨π, i, e⟩ := s.source.exists_sum pure_unit
    have (n : _) : K.ρ (ker (toMappingCone p.b ⊡ s.x) ≫ toMappingCone p.b ⊡ (π n ≫ i n)) ≤ θ := by
      obtain ⟨q, u, v⟩ := K.exists_back (ker (toMappingCone p.b ⊡ s.x) ≫ 𝟙 F ⊡ π n) (toMappingCone p.b)
      obtain ⟨r, ⟨β, y, k⟩, o⟩ := spans q.X _ (half_pos z)
      have t := top _ <| c.join m ⟨β, y, map_core q.b k fun r y => by
        filter_upwards [K.eventually_best (toMappingCone p.b) h, inside m] with x k o
        grw [le_right₁, u, K.kernel_le (exact_cokernel₂ _) best k (K.of_null (exact_ker _).null), o]⟩
      have g := K.ghost (exact_cokernel₂ r.b) (𝟙 _) (q.b ≫ toMappingCone p.b)
      rw [Part.ρ_join, Category.assoc] at t
      rw [Category.id_comp, Category.id_comp] at g
      exact (K.le_of_comp (𝟙 _) (𝟙 _ ⊡ i n) (by simp)).trans (v.ge.trans (by linarith))
    have k := K.kernel (f := toMappingCone p.b ⊡ 𝟙 _) (g := 𝟙 _ ⊡ s.x) (u := ker (toMappingCone p.b ⊡ s.x)) (by simpa using exact_ker _)
    have u := (K.sum_le .univ _).trans (Finset.sum_le_sum fun n _ => this n)
    rw [← Preadditive.comp_sum, ← Cx.tensor_sum, e] at u
    simp [ρ_sec, ρ_source, s.ratio'] at k u
    exact (s.cancel (by unfold nullity; linarith)).trans l.le
  refine ⟨S, c, fun p ⟨β, z, m⟩ => ⟨β, z, subset_core (S := core (Γ β) T) (T := S) (fun _ k => ⟨β, z, k⟩) (fun _ => kills_core) m⟩, ?_, fun ε z => (fast z).mono fun _ k => k.imp fun _ k => k.1⟩
  have (r : ℚ) : ∀ᶠ x : Grid 𝔅 w in generic, (0 : ℝ) < r → ∀ᶠ p in along S, K.corank p.b (x.corner a b h) ≤ r := eventually_imp_distrib_left.2 fun z => by
    obtain ⟨p, m, k⟩ := c.corank K w z
    obtain ⟨q, ⟨n, l⟩, s, -, u⟩ := ((along_ge m).and (fast (half_pos z))).exists
    exact s.eventually_generic_beats.mono fun x g => k q n _ (by unfold corank at u; linarith [g a b h K q.b, Part.ρ_le l (K.tw 0 w)])
  obtain ⟨x, slow⟩ := (eventually_countable_forall.2 this).exists
  generalize x.corner a b h = s at slow
  refine ⟨s, fun t v ε z => ?_⟩
  obtain ⟨p, m, k⟩ := c.corank (K.tw 0 w) t (half_pos z)
  obtain ⟨M, y, g⟩ := gen m pos v
  obtain ⟨q, n, -, l, u⟩ := g _ (half_pos (half_pos z))
  obtain ⟨θ, z, e⟩ := exists_pos_mul_lt (half_pos z) (M : ℝ)
  obtain ⟨r, z, o⟩ := exists_rat_btwn z
  filter_upwards [slow r z, k q n y (by unfold corank at u; linarith [Part.ρ_le l ((K.tw 0 w).tw 0 t)])] with p i j
  have := K.corank_mul p.b s y rfl rfl
  grw [i, j, o.le, corank, rank_mul_le_left'] at this
  rw [corank, tw_tw, add_comm t, add_zero]; linarith

end SteinbergForms.Round
