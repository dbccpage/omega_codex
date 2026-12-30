import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.KoszulHomology

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Products.Rough.Remote

open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Finset Submodule
open scoped ENNReal

section

variable {R V W : Type} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] (G : Gauge R)

theorem gauge_via (f : V →ₗ[R] W) (Y : Submodule R W) (U T : Submodule R V) : G U T ≤ G (U.map f) Y + G (U ⊓ Y.comap f) T := by
  rw [G.map_left, ← G.self_inf U (Y.comap f)]; exact G.triangle ..

def spot (D : Module.End R V) (A B : Submodule R V) : ℝ≥0∞ := G (B ⊓ D.ker) (A.map D)

theorem spot_map {D : Module.End R V} {E : Module.End R W} {f : V →ₗ[R] W} {A B C : Submodule R V} (sq : ∀ v, D (D v) = 0) (comm : ∀ v, f (D v) = E (f v))
    (first : ∀ v ∈ A, D v ∈ B) (second : ∀ v ∈ B, D v ∈ C) : letI I := spot G E (A.map f) (B.map f); letI K := spot G D (B ⊓ f.ker) (C ⊓ f.ker)
    spot G D A B ≤ I + spot G D (A ⊓ f.ker) (B ⊓ f.ker) ∧ I ≤ K + spot G D A B ∧ K ≤ spot G D B C + I := by
  have fix : B ⊓ ((A.map f).map E).comap f ≤ B ⊓ f.ker ⊔ A.map D := by
    rintro u ⟨m, _, ⟨x, k, rfl⟩, e⟩
    exact mem_sup.2 ⟨u - D x, ⟨sub_mem m (first x k), by simp [comm, e]⟩, _, ⟨x, k, rfl⟩, sub_add_cancel ..⟩
  refine ⟨(gauge_via G f _ ..).trans (add_le_add (G.mono_left (map_le_iff_le_comap.2 fun v m => ⟨⟨v, m.1, rfl⟩, by simp [← comm, show D v = 0 from m.2]⟩)) ?_), ?_, ?_⟩
  · refine (G.mono_left fun u m => ?_).trans ((G.sup_self (B ⊓ f.ker ⊓ D.ker) (A.map D)).trans_le (G.anti_right (map_mono inf_le_left)))
    obtain ⟨y, k, _, ⟨x, o, rfl⟩, rfl⟩ := mem_sup.1 (fix ⟨m.1.1, m.2⟩)
    exact add_mem_sup ⟨k, by simpa [sq] using m.1.2⟩ ⟨x, o, rfl⟩
  · refine (G.mono_left (show B.map f ⊓ E.ker ≤ (B ⊓ f.ker.comap D).map f from fun _ ⟨⟨v, m, e⟩, z⟩ => ⟨v, ⟨m, (comm v).trans (e ▸ z)⟩, e⟩)).trans ((G.map_left ..).trans_le
      ((gauge_via G D _ ..).trans (add_le_add (G.mono_left (map_le_iff_le_comap.2 fun v m => ⟨⟨second v m.1, m.2⟩, sq v⟩)) ?_)))
    refine le_trans (G.mono ?_ (sup_le ?_ (LinearMap.ker_le_comap f))) ((G.sup_sup ..).trans (add_le_of_le_of_nonpos (le_refl (G (B ⊓ D.ker) (A.map D))) (G.self f.ker).le))
    · exact fun u ⟨m, x, k, e⟩ => mem_sup.2 ⟨u - x, ⟨sub_mem m.1 k.1, by simp [e]⟩, x, k.2, sub_add_cancel ..⟩
    exact map_le_iff_le_comap.2 fun v m => ⟨_, ⟨v, m, rfl⟩, (comm v).symm⟩
  refine (gauge_via G .id (B.map D) ..).trans (add_le_add (G.mono_left (map_le_iff_le_comap.2 fun _ m => ⟨m.1.1, m.2⟩)) ?_)
  refine (G.mono_left (show _ ≤ (B ⊓ f.ker.comap D).map D by rintro u ⟨m, v, k, (rfl : D v = u)⟩; exact ⟨v, ⟨k, m.1.2⟩, rfl⟩)).trans ((G.map_left ..).trans_le
    ((gauge_via G f _ ..).trans (add_le_of_le_of_nonpos (G.mono_left (map_le_iff_le_comap.2 fun v m => ⟨⟨v, m.1, rfl⟩, (comm v).symm.trans m.2⟩)) (G.eq_zero ?_).le)))
  exact ((inf_le_inf_right _ inf_le_left).trans fix).trans (sup_le (le_comap_map ..) (map_le_iff_le_comap.2 fun v _ => by rw [mem_comap, mem_comap, sq]; exact zero_mem _))

end

variable {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] {k : ℕ}
  {L M N : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} {z : Fin k → Subring.center B} {a e : G} {p : ℤ}

variable (k M a e p) in
def level : Submodule Kᵐᵒᵖ (∀ T : Finset (Fin k), M.obj (a + #T • e)) := .pi .univ fun T => if #T = p then ⊤ else ⊥

theorem mem_level {v} : v ∈ level k M a e p ↔ ∀ T : Finset _, #T ≠ p → v T = 0 := forall_congr' fun T => by by_cases h : #T = p <;> simp [h]

variable (p) in
def only (v : ∀ T : Finset (Fin k), M.obj (a + #T • e)) (T : Finset (Fin k)) := if #T = p then v T else 0

theorem only_mem (v) : only p v ∈ level k M a e p := mem_level.2 fun _ n => ite_eq_right n

theorem diff_only (v) : Whole.diff M z e a (only p v) = only (p + 1) (Whole.diff M z e a v) := funext fun T => by
  have key {i} (m : i ∈ T) : #(T.erase i) = p ↔ #T = p + 1 := by have := card_erase_add_one m; omega
  simp +contextual only [only, Whole.diff_apply, key]
  split_ifs <;> simp

theorem diff_level {q} (h : p + 1 = q) (v) (m : v ∈ level k M a e p) : Whole.diff M z e a v ∈ level k M a e q := by
  rw [← show only p v = v from funext fun T => ite_eq_left_iff.2 fun n => (mem_level.1 m T n).symm, diff_only, h]; exact only_mem _

theorem map_level (f : M ⟶ N) : (level k M a e p).map (onChains f e a) = level k N a e p ⊓ .pi .univ fun _ => (f.app _).hom.range :=
  le_antisymm (map_le_iff_le_comap.2 fun v m => ⟨mem_level.2 fun T n => by simp [mem_level.1 m T n], fun T _ => ⟨v T, rfl⟩⟩) fun v m => by
    choose w eq using (m.2 · trivial)
    exact ⟨only p w, only_mem w, funext fun T => by by_cases n : #T = p; exacts [by simpa [only, n] using eq T, by simp [only, n, mem_level.1 m.1 T n]]⟩

variable (z a e) in
def homAt (M : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)) (p : ℤ) : ℝ≥0∞ := spot Rk (Whole.diff M z e a) (level k M a e (p - 1)) (level k M a e p)

variable (z a e) in
def imAt (f : M ⟶ N) (p : ℤ) : ℝ≥0∞ := spot Rk (Whole.diff N z e a) ((level k M a e (p - 1)).map (onChains f e a)) ((level k M a e p).map (onChains f e a))

theorem homAt_out (h : p < 0 ∨ k < p) : homAt z a e M p = 0 := Rk.eq_zero fun v m =>
  (show v = 0 from funext fun T => mem_level.1 m.1 T (by have := card_finset_fin_le T; omega)) ▸ zero_mem _

theorem size_level : Rk (level k M a e p) ⊥ = ∑ T : Finset (Fin k), if #T = p then Rk (⊤ : Submodule Kᵐᵒᵖ (M.obj (a + #T • e))) ⊥ else 0 := by
  rw [← pi_univ_bot, level, Rk.pi]; exact sum_congr rfl fun _ _ => by split_ifs <;> simp

theorem homAt_le : homAt z a e M p ≤ Rk (level k M a e p) ⊥ := Rk.mono inf_le_left bot_le

variable (z) in
theorem level_le : Rk (level k M a e p) ⊥ ≤ Rk (level k M a e (p + 1)) ⊥ + (homAt z a e M p + Rk (level k M a e (p - 1)) ⊥) :=
  (gauge_via Rk (Whole.diff M z e a) ⊥ ..).trans (add_le_add (Rk.mono_left (map_le_iff_le_comap.2 (diff_level rfl)))
    ((Rk.triangle ..).trans (add_le_add le_rfl ((Rk.map_left ..).trans_le (Rk.anti_right bot_le)))))

theorem imAt_of_onto (f : M ⟶ N) (null : ∀ b, Rk ⊤ (f.app b).hom.range = 0) : imAt z a e f p = homAt z a e N p := by
  have le p := (map_level (k := k) (a := a) (e := e) (p := p) f).trans_le inf_le_left
  have zero p : Rk (level k N a e p) ((level k M a e p).map (onChains f e a)) = 0 := by
    rw [map_level, Rk.self_inf, level, Rk.pi]; exact sum_eq_zero fun _ _ => nonpos_iff_eq_zero.1 ((Rk.mono_left le_top).trans (null _).le)
  exact le_antisymm ((Rk.triangle ..).trans (add_le_of_le_of_nonpos (Rk.mono_left (inf_le_inf_right _ (le p))) ((Rk.map_le ..).trans (zero _).le)))
    ((Rk.triangle ..).trans (add_le_of_nonpos_of_le ((Rk.inf_inf ..).trans (add_nonpos (zero p).le (Rk.self ..).le)) (Rk.anti_right (map_mono (le _)))))

variable (deg : ∀ i, (z i).1 ∈ 𝒜 e)

include deg

theorem diff_twice (v) : Whole.diff M z e a (Whole.diff M z e a v) = 0 := funext fun T => Whole.of_injective <| by
  have := congrFun (Whole.d_of (M := M) deg (Whole.diff M z e a v)) T
  rw [← Whole.d_of deg, Koszul.d_d] at this; simpa only [Pi.zero_apply, map_zero] using this.symm

theorem imAt_of_into (f : M ⟶ N) (null : ∀ b, Rk (f.app b).hom.ker ⊥ = 0) : imAt z a e f p = homAt z a e M p := by
  have zero A U : spot Rk (Whole.diff M z e a) A (U ⊓ (onChains f e a).ker) = 0 := nonpos_iff_eq_zero.1 <|
    (Rk.mono (show U ⊓ (onChains f e a).ker ⊓ (Whole.diff M z e a).ker ≤ Submodule.pi .univ fun T : Finset (Fin k) => (f.app (a + #T • e)).hom.ker from fun _ m T _ => congrFun m.1.2 T) (pi_univ_bot.trans_le bot_le)).trans
      ((Rk.pi ..).trans (sum_eq_zero fun _ _ => null _)).le
  obtain ⟨x, y, -⟩ := spot_map Rk (diff_twice (a := a) deg) (onChains_diff f) (diff_level (sub_add_cancel p 1)) (diff_level rfl)
  rw [zero] at x y; exact le_antisymm (y.trans (zero_add _).le) (x.trans (add_zero _).le)

variable (a) in
theorem imAt_exact {f : L ⟶ M} {g : M ⟶ N} {w} (h : (ShortComplex.mk f g w).Exact) (p) : homAt z a e M p ≤ imAt z a e g p + imAt z a e f p ∧
    imAt z a e g p ≤ imAt z a e f (p + 1) + homAt z a e M p ∧ imAt z a e f (p + 1) ≤ homAt z a e M (p + 1) + imAt z a e g p := by
  have eq p : (level k L a e p).map (onChains f e a) = level k M a e p ⊓ (onChains g e a).ker := (map_level f).trans <| congrArg _ <| Submodule.ext fun v => by
    have same b : (f.app b).hom.range = (g.app b).hom.ker := ((GrMod.exact_iff _).1 h b).moduleCat_range_eq_ker
    simp only [same, Submodule.mem_pi, Set.mem_univ, forall_const, LinearMap.mem_ker, funext_iff]; rfl
  simpa only [imAt, homAt, eq, add_sub_cancel_right] using spot_map Rk (diff_twice (a := a) deg) (onChains_diff g) (diff_level (sub_add_cancel p 1)) (diff_level rfl)

theorem tsum_homAt_le (C : CochainComplex (GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)) ℤ) (exact : ∀ j, (Whole.diff (C.X j) z e a).ker ≤ (Whole.diff (C.X j) z e a).range)
    {s : ℤ} (last : s = 0 ∨ s = k) {c} (small : ∀ p, p + 2 ≤ s ∨ s + 2 ≤ p → ∑' j, homAt z a e (C.homology j) p ≤ c) (p) :
    ∑' j, homAt z a e (C.homology j) p ≤ (k + 1 : ℕ) * c + (k + 1 : ℕ) * c := by
  have none j p : homAt z a e (C.X j) p = 0 := Rk.eq_zero fun v m => let ⟨w, h⟩ := exact j m.2
    ⟨_, only_mem w, by rw [diff_only, h, sub_add_cancel]; exact funext fun T => ite_eq_left_iff.2 fun n => (mem_level.1 m.1 T n).symm⟩
  have bound j p : imAt z a e (C.toCycles j (j + 1)) p = homAt z a e (C.cycles j) (p + 1) := by
    have w : C.iCycles j ≫ C.toCycles j (j + 1) = 0 := (cancel_mono (C.iCycles _)).1 (by simp)
    obtain ⟨-, x, y⟩ := imAt_exact a deg (w := w) ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono (S₁ := .mk _ _ w) (S₂ := .mk _ _ (C.iCycles_d j (j + 1)))
      ⟨𝟙 _, 𝟙 _, C.iCycles _, by simp, by simp⟩).2 (ShortComplex.exact_of_f_is_kernel _ (C.cyclesIsKernel j (j + 1) (by simp)))) p
    rw [none, imAt_of_into deg (C.iCycles j) fun b => Rk.eq_zero ((ModuleCat.mono_iff_ker_eq_bot _).1 ((GrMod.mono_iff _).1 inferInstance b)).le] at x y
    exact le_antisymm (x.trans (add_zero _).le) (y.trans (zero_add _).le)
  obtain ⟨Z, zero, steps⟩ : ∃ Z : ℤ → ℝ≥0∞, (∀ p : ℤ, p < 0 ∨ k < p → Z p = 0) ∧ ∀ p, letI T := ∑' j, homAt z a e (C.homology j) p
      Z p ≤ T + Z (p + 1) ∧ T ≤ Z (p + 1 + 1) + Z p ∧ Z (p + 1 + 1) ≤ Z (p + 1) + T := by
    refine ⟨fun p => ∑' j, homAt z a e (C.cycles j) p, fun p h => by simp only [homAt_out h, tsum_zero], fun p => ?_⟩
    have h j := imAt_exact a deg (ShortComplex.exact_of_g_is_cokernel (.mk _ _ (C.toCycles_comp_homologyπ j (j + 1))) (C.homologyIsCokernel j (j + 1) (by simp))) p
    have onto j := imAt_of_onto (z := z) (a := a) (e := e) (p := p) (C.homologyπ j) fun b => Rk.eq_zero ((ModuleCat.epi_iff_range_eq_top _).1 ((GrMod.epi_iff _).1 inferInstance b)).ge
    have shift (X : ℤ → _) p : ∑' j, homAt z a e (X (j + 1)) p = ∑' j, homAt (K := K) (𝒜 := 𝒜) z a e (X j) p := (Equiv.addRight 1).tsum_eq fun j => homAt z a e (X j) p
    simp only [bound, onto] at h
    refine ⟨?_, ?_, ?_⟩
    · simpa only [ENNReal.tsum_add, shift (C.cycles ·), shift (C.homology ·)] using ENNReal.tsum_le_tsum (h · |>.1)
    · simpa only [ENNReal.tsum_add, shift (C.cycles ·), shift (C.homology ·)] using ENNReal.tsum_le_tsum (h · |>.2.1)
    simpa only [ENNReal.tsum_add, shift (C.cycles ·), shift (C.homology ·)] using ENNReal.tsum_le_tsum (h · |>.2.2)
  suffices ∀ p, Z p ≤ (k + 1 : ℕ) * c from (steps p).2.1.trans (add_le_add (this _) (this _))
  have up (n : ℕ) : ∀ p < (n : ℤ), p ≤ s → Z p ≤ n * c := n.rec (fun p l _ => (zero p (.inl l)).trans_le bot_le) fun n ih p x y => by
    obtain ⟨p, rfl⟩ : ∃ q, p = q + 1 + 1 := ⟨p - 2, by omega⟩
    exact (steps p).2.2.trans ((add_le_add (ih _ (by omega) (by omega)) (small p (by omega))).trans_eq (by push_cast; ring))
  have down (n : ℕ) : ∀ p : ℤ, k < p + n → s + 2 ≤ p → Z p ≤ n * c := n.rec (fun p l _ => (zero p (.inr (by simpa using l))).trans_le bot_le) fun n ih p x y =>
    (steps p).1.trans ((add_le_add (small p (.inr y)) (ih _ (by omega) (by omega))).trans_eq (by push_cast; ring))
  intro p
  obtain l | l | ⟨rfl, rfl⟩ | l : k < p ∨ p ≤ s ∨ s = 0 ∧ p = -1 + 1 + 1 ∨ s + 2 ≤ p := by omega
  exacts [(zero p (.inr l)).trans_le bot_le, up _ p (by omega) l,
    (steps _).2.2.trans (add_le_of_le_of_nonpos (up _ _ (by omega) le_rfl) (by simp [homAt_out])), down _ p (by omega) l]

end FormsAsCovers.Summit.Products.Rough.Remote
