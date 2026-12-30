import Gln.GaussianModel.SteinbergForms.FactorTheorem.FactorTheorem.ExtensionStability
import Gln.GaussianModel.SteinbergForms.Variety.Dense
import Gln.GaussianModel.SteinbergForms.Variety.Limit
import Gln.GaussianModel.MaassForms.RichFields.UltralimitMaps

noncomputable section

namespace SteinbergForms

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset SteinbergForms.Frame Twin

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P I : Type} [MulAction G P] {S : Variety Ω G P} {F : S.Ground} {𝒰 : Ultrafilter I}
  {t : I → Width} {S' : Variety (FieldUltrapower 𝒰 Ω) G (I → P)} {H : Set G}

theorem Twin.exists_sites (J : Type) [Countable J] : ∃ R : Option J → Set Site, (∀ j, (R j).Countable) ∧ (Pairwise fun j k => Disjoint (R j) (R k)) ∧
    ∀ (Z : J → Set Site) (A : Set Site), A.Countable → (Pairwise fun j k => Disjoint (Z j) (Z k)) → ∃ g : Equiv.Perm Site, ∀ s ∈ A,
      ∃ k, g s ∈ R k ∧ ∀ j, s ∈ Z j ↔ k = some j := by
  obtain ⟨f, i⟩ := exists_injective_nat (Option J × ℕ)
  let e := (⟨f, i⟩ : _ ↪ _).trans (Infinite.natEmbedding Site)
  refine ⟨fun j => Set.range fun n => e (j, n), fun _ => Set.countable_range _, fun j k n => Set.disjoint_range_iff.2 (by simp [n]), fun Z A a d => ?_⟩
  have slot s : ∃ k : Option J, ∀ j, s ∈ Z j ↔ k = some j := by
    by_cases! h : ∃ j, s ∈ Z j
    exacts [h.elim fun j m => ⟨some j, fun k => ⟨fun n => congrArg _ (d.eq (Set.not_disjoint_iff.2 ⟨s, m, n⟩)), by rintro ⟨⟩; exact m⟩⟩, ⟨none, by simpa⟩]
  choose k h using slot
  obtain ⟨f, i⟩ := Set.countable_iff_exists_injOn.1 a
  exact (Site.exists_extend a (f := fun s => e (k s, f s)) fun _ a _ b h => i a b congr($(e.injective h).2)).imp fun g e s m =>
    ⟨k s, ⟨_, (e s m).symm⟩, h s⟩

namespace Variety

variable [IsRich Ω]

theorem frequently_pi (l : S'.frames ⊆ limits 𝒰 t fun _ => S) {s : I → Set P} (h : ∀ i, s i ∈ S.generic) : ∃ᶠ x in S'.generic, ∀ i, x i ∈ s i := by
  refine S'.ground.frequently_generic (s := {x | ∀ i, x i ∈ s i}) fun U m => Eventually.frequently ?_
  obtain ⟨T, mem, lim⟩ := l m
  filter_upwards [Cell.thin_ne_zero, Cell.thin_support S.nhd_mem, Cell.thin_peak_le (U.width_pos.smul (inv_pos.2 S.bound_pos))] with α ne supp peak
  refine bot_unique (le_trans (le_iInf fun y => inf_eq_left.1 (eq_of_le_of_rk_le inf_le_left (le_of_forall_pos_le_add fun ε p => ?_)))
    (S'.iInf_K_eq_bot m ne).le)
  obtain ⟨Z, _, e⟩ := exists_ultralimit_eq (⨅ (x : I → P) (_ : ∀ i, x i ∈ s i), U.K x α)
  choose x le k using fun i => ((eventually_rk_inf_K (lim.fits (mem i) supp ((le_inv_smul_iff_of_pos S.bound_pos).1 peak)).toWide (Z i) (y i) p).and (h i)).exists
  have := lim.hasLim_K
  refine (rk_mono (le_inf le_rfl (iInf₂_le x k))).trans ?_
  rw [← e, lim.K, lim.K, ← ultralimit_inf, ← ultralimit_inf]
  exact le_of_tendsto_of_tendsto' (tendsto_rk_ultralimit ..) ((tendsto_rk_ultralimit ..).add_const ε) le

namespace Ground.HasForms

theorem of_limits (h : F.HasForms H) (p : ∀ i, (t i).Pos) {F' : S'.Ground} (const : F.const.upow 𝒰 ≤ F'.const)
    (frames : ∀ T U, (∀ i, T i ∈ F.frames) → IsLim t T U → U ∈ F'.frames) (l : S'.frames ⊆ limits 𝒰 t fun _ => S) : F'.HasForms H := by
  refine Uniformly.imp h fun {U c n w α β ψ b ε} h => ?_
  obtain ⟨R, r, apart, move⟩ := exists_sites (Option (Fin c) × Fin 2)
  replace h z : ∃ Φ : Form Ω P U c n, Φ.Over F ∧ Φ.Normal ∧ Φ.Serves S.AtMost (t z * w · ·) (t z • α) (t z • β) (t z • ψ) b ε ∧ Φ.LiesOn (⋃ j, R j) ∧
      (∀ j i, (Φ.T j i).sites ⊆ R (some j)) ∧ On (R none) Φ.B := by
    obtain ⟨Φ, o, m, s⟩ := h _ (p z)
    obtain ⟨A, a, on⟩ := Site.exists_large Φ.eventually_liesOn
    obtain ⟨g, k⟩ := move (fun j => ⋃ i, (Φ.T j i).sites) A a fun j k n => by simp [s.sites n]
    obtain ⟨Ψ, f, o⟩ := o.exists_move g
    have sub : g '' A ⊆ ⋃ j, R j := Set.image_subset_iff.2 fun s m => Set.mem_iUnion.2 ((k s m).imp fun _ => And.left)
    have slot j i : (Ψ.T j i).sites ⊆ R (some j) := f.sites j i ▸ Set.image_subset_iff.2 fun s m =>
      have ⟨_, a, b⟩ := k s (on.T j i m); (b j).1 (Set.mem_iUnion_of_mem i m) ▸ a
    refine ⟨Ψ, o, f.normal (m trivial), f.serves s fun _ _ => id, ⟨fun j i => Set.subset_iUnion_of_subset _ (slot j i),
      fun a i => f.R a i ▸ On.mono (On.image (on.R a i) g) sub, fun a i => f.image a i ▸ On.mono (On.image (on.image a i) g) sub,
      f.B ▸ On.mono (On.image on.B g) sub⟩, slot, ?_⟩
    have off : On (⋃ j, ⋃ i, (Φ.T j i).sites)ᶜ Φ.B := on_compl_iUnion fun j => on_compl_iUnion (s.on_B j)
    refine f.B ▸ On.mono (On.image (On.inter on.B off) g) (Set.image_subset_iff.2 fun s m => ?_)
    obtain ⟨_ | j, a, b⟩ := k s m.1
    exacts [a, (m.2 (Set.mem_iUnion_of_mem j ((b j).2 rfl))).elim]
  choose Φ o normal s on slot off using h
  replace s z := (o z).serves_eventually (s z)
  obtain ⟨z₀⟩ := nonempty_of_neBot (𝒰 : Filter I)
  have pos j i : (w j i).Pos := fun k => pos_of_mul_pos_right (((s z₀).width j i ▸ ((Φ z₀).T j i).width_pos) k) (p z₀ k).le
  have sum j : 0 < ∑ i, G.vol (w j i) := sum_pos (fun i _ => G.vol_pos (pos j i)) univ_nonempty
  choose T lim width sites using fun j i => exists_isLim 𝒰 (pos j i) (fun z => (s z).width j i) (r _) (slot · j i) (div_pos (G.vol_pos (pos j i)) (sum j)) <|
    .of_forall fun z => by
      have le (A : Finset (Fin (n + 1))) : rk (A.sup fun i => ((Φ z).T j i).space) ≤ ∑ i ∈ A, rk ((Φ z).T j i).space := by
        induction A using cons_induction with
        | empty => simp
        | cons i A _ h => grw [sup_cons, sum_cons, ← h, ← rk_sup_add_inf]; exact le_add_of_nonneg_right (rk_nonneg _)
      have := le univ
      simp only [normal z j, rk_top, Nat.card_unique, Nat.cast_one, rk_space, (s z).unit_eq j _ i, (s z).width, G.vol_mul, ← mul_sum] at this
      rw [div_le_iff₀ (sum j), rk_space, (s z).width, G.vol_mul]
      linarith [mul_le_mul_of_nonneg_right this (G.vol_pos (pos j i)).le]
  have all := Set.countable_iUnion r
  have a₁ j i := (lim j i).hasLim_space; have a₂ j i := (lim j i).hasLim_K; have a₃ a i := HasLim.of_on all fun z => (on z).R a i
  have a₄ a i := HasLim.of_on all fun z => (on z).image a i; have a₅ := HasLim.of_on all fun z => (on z).B
  have a₆ i : HasLim fun z => (Φ z).space i := by unfold Form.space; infer_instance
  let Ψ : Form (FieldUltrapower 𝒰 Ω) (I → P) U c n := ⟨T, fun a i => ulim 𝒰 fun z => (Φ z).R a i, fun a i => ulim 𝒰 fun z => (Φ z).image a i, ulim 𝒰 fun z => (Φ z).B⟩
  have space i : Ψ.space i = ulim 𝒰 fun z => (Φ z).space i := by simp only [Form.space, ultralimit_finsetInf, Ψ, (lim ..).space]
  have most {f : I → P → ℝ} {f' r r'} (h : ∀ z, ∀ s > r z, ∀ᶠ x in S.generic, f z x < s) (a : ∀ x : I → P, Tendsto (fun z => f z (x z)) 𝒰 (𝓝 (f' x)))
      (b : Tendsto r 𝒰 (𝓝 r')) : S'.AtMost f' r' := fun s lt =>
    (frequently_pi l fun z => h z (r z + (s - r') / 2) (by linarith)).mono fun x h =>
      (le_of_tendsto_of_tendsto' (a x) (b.add_const _) fun z => (h z).out.le).trans_lt (by linarith)
  refine ⟨Ψ, ⟨fun j i => frames _ _ (fun z => (o z).mem j i) (lim j i), fun a i => const ⟨_, a₃ a i, fun z => (o z).R a i, rfl⟩,
    fun a i => const ⟨_, a₄ a i, fun z => (o z).image a i, rfl⟩, const ⟨_, a₅, fun z => (o z).B, rfl⟩⟩, fun _ j => ?_,
    ⟨fun n _ _ => by simpa only [Ψ, sites] using apart (by simpa using n), fun j i i' => ?_, fun a k i i' => ?_, fun j i => ?_, fun a i => ?_, fun a i => ?_,
      fun a i => space i ▸ ultralimit_mono₄ (.of_forall fun z => (s z).image_le a i), fun a i => ?_⟩, width, le_rk_ultralimit (.of_forall fun z => (s z).le_rk),
    fun a i k => most (fun z => (s z).leak a i k) (fun x => ?_) tendsto_const_nhds, most (fun z => (s z).spill) (fun x => ?_) ?_⟩
  · simp only [Ψ, (lim ..).space]
    rw [← ultralimit_finsetSup _ fun z i => ((Φ z).T j i).space]; simp only [normal _ j]; simp
  · exact tendsto_nhds_unique (lim j i).tendsto_unit (by simpa only [(s _).unit_eq j i i'] using (lim j i').tendsto_unit)
  · simp only [Ψ, (lim ..).space, (s _).own a k i i']
  · exact On.compl (on_ultralimit (.of_forall off)) (sites j i ▸ apart nofun)
  · rw [space, ← ultralimit_map₂, ← ultralimit_pow]; simp only [(s _).total]
  · rw [space, ← ultralimit_map₂]; exact ultralimit_mono₄ (.of_forall fun z => (s z).into a i)
  · simpa only [ultralimit_relImage, ultralimit_map₂] using ultralimit_mono₄ (𝒰 := 𝒰) (.of_forall fun z => (s z).image_succ a i)
  · unfold Form.jetActionDefectLeak; convert tendsto_exc_ultralimit 𝒰 _ _ using 3 <;> try infer_instance
    all_goals simp only [Ψ, (lim ..).K, ultralimit_relImage, ultralimit_pi, ultralimit_sup, Cell.scale_about]
  · unfold Form.spill; convert tendsto_exc_ultralimit 𝒰 _ _ using 3 <;> try infer_instance
    · rw [space]; simp only [Ψ, (lim ..).K, ultralimit_inf]
    · simp only [Ψ, (lim ..).K, ultralimit_sup, ultralimit_finsetSup]
  · rw [Form.unit, space]
    refine (((tendsto_rk_ultralimit 𝒰 _).div_const _).const_mul _).congr fun z => ?_
    have := G.vol_pos (p z)
    simp only [Form.unit, Ψ, width, (s z).width, G.vol_mul, Fin.prod_univ_two, Cell.area_scale (p z)]; field_simp

theorem limit (h : S.ground.HasForms H) (f : S.IsFull) (p : ∀ i, (t i).Pos) (s : limits 𝒰 t (fun _ => S) ⊆ S'.frames)
    (s' : S'.frames ⊆ limits 𝒰 t fun _ => S) : S'.ground.HasForms H := (h.normalise f).of_limits p le_top (fun T _ m h => s ⟨T, m, h⟩) s'

end Ground.HasForms

end Variety

end SteinbergForms
