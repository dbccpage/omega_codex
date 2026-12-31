import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.LatticeIntersectionEstimates

namespace FormsAsCovers.Summit.Robustness
open QuaternionForms RamanujanBound Submodule Join
open scoped ENNReal
variable {R V W : Type} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] {G : Gauge R} {δ : ℝ≥0∞} {S : Submodule R (V × W)} {top bot U U₁ : Submodule R V}
  {A Z row A₁ K : Submodule R W}

theorem Join.fam_eq [BigLength R] [Gauged R] (A B : Submodule R V) : Grand.ParametrisedFamilies.gauge R A B = Gauged.gauge A B :=
  (Gauged.eq (.of R (A.map B.mkQ))).trans ((Gauged.gauge.top_bot_subtype (A.map B.mkQ)).trans (by rw [Gauge.map_bot, ker_mkQ]))

theorem Join.gauge_inf {a b} {A B C : Submodule R V} (h : G A B ≤ a) (k : G A C ≤ b) : G A (B ⊓ C) ≤ a + b := by
  simpa using (G.inf_inf ..).trans (add_le_add h k)

theorem Join.gauge_image (f : V →ₗ[R] W) {A B : Submodule R V} {A' B'} (a : A ≤ comap f A') (b : A ⊓ comap f B' ≤ B) : G A B ≤ G A' B' := by
  grw [← b, G.self_inf, ← G.map_left, map_le_iff_le_comap.2 a]

theorem Join.fam_eq' [BigLength R] [Gauged R] : Grand.ParametrisedFamilies.gauge R = Gauged.gauge := by
  have : @Gauge.of _ _ (Grand.ParametrisedFamilies.gauge R) = @Gauge.of _ _ Gauged.gauge := by ext; exact fam_eq ..
  revert this; cases Grand.ParametrisedFamilies.gauge R; cases Gauged.gauge (R := R); rintro rfl; rfl

theorem Relates.total (h : Relates G S top bot A Z δ) : G U ((U.prod row ⊓ S).map (.fst ..)) ≤ G U top + δ + G A row := by
  refine gauge_step (U' := (U.prod A ⊓ S).map (.fst ..)) ((G.triangle ..).trans (add_le_add le_rfl h.fst))
    (le_sup_of_le_left fun _ ⟨m, v, k, e⟩ => ⟨v, ⟨⟨Set.mem_of_eq_of_mem e m, k.2⟩, k.1⟩, e⟩) ((G.map_le ..).trans ((G.inf_inf ..).trans (by simp [G.prod])))

set_option maxHeartbeats 800000 in
theorem Relates.hasFormalLengths_prod [BigLength R] (h : Relates G S top bot A Z δ) (eq : Grand.ParametrisedFamilies.gauge R = G) :
    G U top ≤ δ → G top (U ⊔ bot) ≤ δ → G U U₁ ≤ δ → G U₁ U ≤ δ → G A row ≤ δ → G A A₁ ≤ δ → G A₁ (A ⊔ K) ≤ δ → G (K ⊓ A) Z ≤ δ → G (A₁ ⊓ Z) K ≤ δ → K ≤ A₁ →
    G (S ⊓ comap (.fst ..) ⊥) ⊥ ≤ δ →
    Compare.IsNearIsoToQuotients (U₁.prod A₁) (U.prod row ⊓ S) (fun k => (cond k (U₁ ⊓ bot) U₁).prod (cond k A₁ K)) (12 * δ) := by
  unfold Compare.IsNearIsoToQuotients
  rw [eq]
  intro sub fill fore back inside into onto low high le single
  have up {c : ℝ≥0∞} (z : c ≤ 12 := by norm_num) : c * δ ≤ 12 * δ := by gcongr
  have cut : G (U₁.prod A ⊓ S) (U.prod row ⊓ S ⊓ U₁.prod A₁) ≤ δ + δ + δ := gauge_inf ((G.inf_inf ..).trans (by rw [G.self, add_zero, G.prod]; gcongr))
    ((G.mono_left inf_le_left).trans (by rwa [G.prod, G.self, zero_add]))
  have ker : G ((S ⊓ bot.comap (.fst ..)).map (.snd ..) ⊓ A₁) K ≤ δ + δ := gauge_step ((G.mono_left inf_le_left).trans h.ker) (by order) high
  rintro (_ | _) <;> refine ⟨?_, ?_⟩
  · refine (gauge_image (.snd R V W) (A := U₁.prod A₁) (A' := A₁) (B' := (U.prod row ⊓ S ⊓ U₁.prod A₁).map (.snd ..) ⊔ K) (fun _ => And.right) fun v ⟨m, o⟩ => ?_).trans ?_
    · obtain ⟨_, ⟨w, i, rfl⟩, k, j, e⟩ := mem_sup.1 o
      exact mem_sup.2 ⟨w, i, v - w, ⟨U₁.sub_mem m.1 i.2.1, Set.mem_of_eq_of_mem (sub_eq_of_eq_add' e.symm) j⟩, by simp⟩
    let D := U₁ ⊓ (S ⊓ A.comap (.snd ..)).map (.fst ..)
    have first : G top (D ⊔ bot) ≤ δ + (δ + (δ + δ) + 0) :=
      (G.triangle ..).trans (add_le_add fill ((G.sup_sup ..).trans (add_le_add (gauge_inf fore ((G.triangle ..).trans (add_le_add sub h.fst))) (G.self _).le)))
    have second : G A (((D ⊔ bot).prod A ⊓ S).map (.snd ..)) ≤ δ + G top (D ⊔ bot) := gauge_step (U' := (top.prod A ⊓ S).map (.snd ..)) h.snd
      (le_sup_of_le_left fun _ ⟨m, v, k, e⟩ => ⟨v, ⟨⟨k.2, Set.mem_of_eq_of_mem e m⟩, k.1⟩, e⟩) ((G.map_le ..).trans ((G.inf_inf ..).trans (by simp [G.prod])))
    have third : G (((D ⊔ bot).prod A ⊓ S).map (.snd ..)) ((U.prod row ⊓ S ⊓ U₁.prod A₁).map (.snd ..) ⊔ K) ≤ δ + δ + δ + (δ + (δ + δ)) := by
      refine le_trans (G.mono_left ?_) ((G.sup_sup ..).trans (add_le_add ((G.map_le (.snd ..) ..).trans cut)
        (gauge_step (U := (S ⊓ bot.comap (.fst ..)).map (.snd ..) ⊓ A) ((G.mono_left inf_le_right).trans into) (by order) ker)))
      rintro _ ⟨v, ⟨m, r⟩, rfl⟩
      obtain ⟨_, ⟨i, w, k, rfl⟩, b, j, e⟩ := mem_sup.1 m.1
      exact mem_sup.2 ⟨_, ⟨w, ⟨⟨i, k.2⟩, k.1⟩, rfl⟩, _, ⟨⟨v - w, ⟨S.sub_mem r k.1, Set.mem_of_eq_of_mem (s := (bot : Set V)) (sub_eq_of_eq_add' e.symm) j⟩, rfl⟩,
        A.sub_mem m.2 k.2⟩, by simp⟩
    exact le_trans (gauge_step (U' := A) onto (inf_le_right.trans (sup_le_sup_left le_sup_right _))
      ((G.triangle ..).trans (add_le_add (second.trans (add_le_add le_rfl first)) third))) (show δ + (δ + (δ + (δ + (δ + δ) + 0)) + (δ + δ + δ + (δ + (δ + δ)))) ≤ 12 * δ from le_of_eq (by ring))
  · rintro (_ | _); · exact (G.eq_zero inf_le_right).trans_le bot_le
    have graph : G (U.prod row ⊓ S) (A.comap (.snd ..)) ≤ δ + δ + δ := gauge_step (U' := S ⊓ comap (.fst ..) ⊥) (Y := comap (.fst ..) ((U.prod A ⊓ S).map (.fst ..)))
      ((gauge_image (.fst R V W) (A := U.prod row ⊓ S) (A' := U) (fun _ m => m.1.1) inf_le_right).trans (h.total.trans (by grw [G.self, add_zero, sub])))
      (fun v ⟨m, w, i, e⟩ => mem_sup.2 ⟨v - w, ⟨S.sub_mem m.2 i.2, sub_eq_zero.2 e.symm⟩, w, i.1.2, by simp⟩) ((G.anti_right bot_le).trans single)
    refine ((G.triangle _ (U.prod row ⊓ S ⊓ U₁.prod K ⊓ A.comap (.snd ..)) _).trans (add_le_add ((G.self_inf ..).trans_le ((G.mono_left inf_le_left).trans graph)) ?_)).trans
      (le_of_eq_of_le (by ring : δ + δ + δ + (δ + δ) = 5 * δ) up)
    refine le_trans (b := G ((S ⊓ (K ⊓ A).comap (.snd ..)).map (.fst ..)) bot)
      (gauge_image (.fst R V W) (fun v m => ⟨v, ⟨m.1.1.2, m.1.2.2, m.2⟩, rfl⟩) fun _ m => ⟨⟨m.1.1.2.1, m.2⟩, le m.1.1.2.2⟩) ?_
    grw [G.triangle _ ((S ⊓ Z.comap (.snd ..)).map (.fst ..)), h.ker', G.map_le, G.inf_inf, G.self, zero_add, G.comap_le, low]
  · refine (gauge_image (.fst R V W) (A := U₁.prod A₁) (B := U.prod row ⊓ S ⊓ U₁.prod A₁ ⊔ (U₁ ⊓ bot).prod A₁) (A' := U₁)
      (B' := (U.prod row ⊓ S ⊓ U₁.prod A₁).map (.fst ..)) (fun _ => And.left) fun v ⟨m, w, i, e⟩ =>
      mem_sup.2 ⟨w, i, v - w, ⟨Set.mem_of_eq_of_mem (sub_eq_zero.2 e.symm) (zero_mem _), A₁.sub_mem m.2 i.2.2⟩, by simp⟩).trans (le_trans ?_ (up (c := 6)))
    grw [G.triangle _ ((U₁.prod A ⊓ S).map (.fst ..)), h.total, G.self, G.triangle U₁ U, back, sub, G.map_le, cut]; exact le_of_eq (by ring)
  rintro (_ | _); swap; · exact (G.eq_zero inf_le_right).trans_le bot_le
  refine le_trans ?_ (ker.trans ((two_mul δ).ge.trans up))
  exact gauge_image (.snd R V W) (fun v m => ⟨⟨v, ⟨m.1.2, m.2.1.2⟩, rfl⟩, m.2.2⟩) fun _ m => ⟨m.1.2.1.1, m.2⟩

end FormsAsCovers.Summit.Robustness
