import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Functions.ClosureProperties

noncomputable section
namespace RankTwoForms.Integers.Orbits.Cover
open GaussianFoundations GaussianFoundations.Galois Maass Planes Leaf Lin.Sub Filter Topology Finset

variable {τ : Scale} {F : Lin} [Tensor F] {𝒜 : Polys τ F} {𝔸 : Type} [Zero 𝔸] (Z : Cover 𝒜 𝔸) {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {g : Equiv.Perm Site}

theorem perm_fix {S : Set Site} {X : F.Sub ι} (o : On S X) (e : ∀ s ∈ S, g s = s) : perm g X = X := o.elim fun _ h => h.2.2 g fun s m => e s (h.1 m)

section
variable {v d : ℕ} {X Y : Adele → F.Sub (Fin v × ι)}

theorem marked_sup (p : ∀ θ, Pure (Z.ring v) (X θ)) (q : ∀ θ, Pure (Z.ring v) (Y θ)) (z : 0 < d) :
    (Z.glue v 0 d v fun θ => X θ ⊔ Y θ) = Z.glue v 0 d v X ⊔ Z.glue v 0 d v Y := by
  refine (eq_of_le_of_rk_le (sup_le (Z.glue_mono fun _ => le_sup_left) (Z.glue_mono fun _ => le_sup_right)) ?_).symm
  have := rk_sup_add_inf (Z.glue v 0 d v X) (Z.glue v 0 d v Y)
  rw [← Z.marked_inf p q, Z.rk_marked p z, Z.rk_marked q z, Z.rk_marked (fun θ => (p θ).inf (q θ)) z, ← avg_add] at this
  simp only [← rk_sup_add_inf (X _) (Y _)] at this
  rw [avg_add, add_left_inj] at this
  rw [Z.rk_marked (fun θ => (p θ).sup (q θ)) z, this]

theorem marked_const {X : F.Sub (Fin v × ι)} (p : Pure (Z.ring v) X) (z : 0 < d) : (Z.glue v 0 d v fun _ => X) = X :=
  (eq_of_le_of_rk_le (Z.le_glue fun _ => le_rfl) (by rw [Z.rk_marked (fun _ => p) z, avg_const z])).symm

theorem marked_map (p : ∀ θ, Pure (Z.ring v) (X θ)) (z : 0 < d) (f : Mat ι κ) :
    (Z.glue v 0 d v fun θ => (X θ).map (f.right _)) = (Z.glue v 0 d v X).map (f.right _) := by
  refine (eq_of_le_of_rk_le (Z.map_glue_le f) ?_).symm
  have k : Pure (Z.ring v) (Lin.Sub.ker (f.right (Fin v))) := Pure.comap (fun _ _ _ m => by rw [Lin.Sub.mem_bot.1 m, map_zero]; exact zero_mem _) f
  have := rk_exact (f.right _) (Z.glue v 0 d v X)
  rw [← Z.marked_const k z, ← Z.marked_inf p fun _ => k, Z.rk_marked p z, Z.rk_marked (fun θ => (p θ).inf k) z] at this
  simp only [← rk_exact (f.right _) (X _)] at this
  rw [avg_add, add_right_inj] at this
  rw [Z.rk_marked (fun θ => (p θ).map f) z, this]

theorem excess_glue_eq_avg_of_pure (p : ∀ θ, Pure (Z.ring v) (X θ)) (q : ∀ θ, Pure (Z.ring v) (Y θ)) (z : 0 < d) :
    exc (Z.glue v 0 d v X) (Z.glue v 0 d v Y) = avg d fun θ => exc (X θ) (Y θ) := by
  simp only [excess_eq_rank_sub_rank_inf₂]; rw [← Z.marked_inf p q, Z.rk_marked p z, Z.rk_marked (fun θ => (p θ).inf (q θ)) z, avg_sub]

theorem perm_glue (e : ∀ s ∈ 𝒜.sites, g s = s) {a m} : perm g (Z.glue v a d m X) = Z.glue v a d m fun θ => perm g (X θ) := by
  simp [glue, perm_fix (Z.on_arc ..) e]

end

theorem off_perm {S : Set Site} {X : F.Sub ι} (e : ∀ s ∈ S, g s = s) (o : On Sᶜ X) : On Sᶜ (perm g X) :=
  On.mono (On.image o g) (by rintro _ ⟨s, n, rfl⟩ m; exact n (g.injective (e _ m) ▸ m))

theorem mem_perm {S : Set Site} {X : F.Sub ι} {Y : F.Sub κ} {T : F.Map ι κ} (e : ∀ s ∈ S, g s = s) (o : On S T.graph) (h : ∀ x ∈ X, T x ∈ Y) :
    ∀ x ∈ perm g X, T x ∈ perm g Y := fun x m => by
  have := (perm g).mono (show X ≤ T.preimage Y from fun x m => Lin.Map.mem_preimage.2 (h x m))
  rw [Lin.Map.preimage, Hom.map_relPreimage, perm_fix o e] at this
  exact Lin.Map.mem_preimage.1 (this m)

variable {A B : Angle × 𝔸 → F.Sub ι} {b b' : ℝ} {J J' : Jet F ι}

variable {Z} in
theorem Inside.perm {c H} (h : Z.Inside b A c H) (e : ∀ s ∈ 𝒜.sites, g s = s) : Z.Inside b (fun z => perm g (A z)) c fun v d => perm g (H v d) := by
  have r : rankOf (fun z => GaussianFoundations.perm g (A z)) = rankOf A := by simp [rankOf]
  refine ⟨h.1, fun z => off_perm e (h.off z), h.steady.map (GaussianFoundations.perm g ·) (by simp), by simpa [r] using h.tendsto, fun v p η q => (h.out v p η q).mono
    fun i ⟨Γ, f, k⟩ => ⟨GaussianFoundations.perm g Γ, Eventually.mono f fun a f => ?_, by simpa [r] using k⟩⟩
  rw [← (GaussianFoundations.perm g).excess_hom_eq, Z.perm_glue e] at f; simpa using f

structure Taylor (b : ℝ) (A : Angle × 𝔸 → F.Sub ι) (J : Jet F ι) : Prop where
  inside (φ : Angle) : Z.Inside b (fun z => A (z.1 + φ, z.2)) (fun _ => b) fun v d => Z.glue v 0 d v fun θ => J v (θ + φ)
  hasLim : HasLim A
  pure (m θ) : Pure (Z.ring m) (J m θ)
  continuous (m) : Continuous (J m)
  stable {m m' f} : m ≤ m' → IsPoly Adm f → ∀ θ, ∀ x ∈ J m' θ, (𝒜.oper (Fin m') (Fin m) fun i p => f i * p).left ι x ∈ J m θ

theorem on_oper (𝒜 : Polys τ F) {T} (h : IsOper Adm T) : (On 𝒜.sites).HasMap (𝒜.oper ι κ T) := 𝒜.hasMap_op _ _ fun _ _ => 𝒜.on (h.block.part ..)

theorem on_polys (𝒜 : Polys τ F) {v} : On 𝒜.sites (𝒜.polys κ v) := (on_oper 𝒜 (.jet .zero _)).image (Class.top _)

theorem on_kernel (𝒜 : Polys τ F) {v α ε} : On 𝒜.sites (𝒜.kernel κ v α ε) :=
  Class.inf _ (on_polys 𝒜) ((on_oper 𝒜 (.jet (.adm _) _)).preimage (Class.bot _))

namespace Taylor
variable {Z}

theorem sections (h : Z.Taylor b A J) : Z.Sections b A := ⟨_, _, by simpa only [add_zero] using h.inside 0⟩

theorem mono (h : Z.Taylor b A J) (l : b ≤ b') : Z.Taylor b' A J := ⟨fun φ => (h.1 φ).mono l fun _ => l, h.2, h.3, h.4, h.5⟩

theorem rotate (h : Z.Taylor b A J) (φ) : Z.Taylor b (fun z => A (z.1 + φ, z.2)) fun m θ => J m (θ + φ) :=
  ⟨fun ψ => by simpa only [add_assoc] using h.1 (ψ + φ), ⟨h.2.out.imp fun _ h => ⟨h.1, fun _ => h.2 _⟩⟩, fun _ _ => h.3 _ _, fun m => (h.4 m).comp (by fun_prop),
    fun l p _ => h.5 l p _⟩

theorem perm (h : Z.Taylor b A J) (e : ∀ s ∈ 𝒜.sites, g s = s) : Z.Taylor b (fun z => perm g (A z)) fun m θ => perm g (J m θ) :=
  have := h.2
  ⟨fun φ => ((h.1 φ).perm e).congr fun _ _ _ => (Z.perm_glue e).symm, inferInstance,
    fun m θ T t => mem_perm e (Class.HasMap.left (Z.on_ring t)) (h.3 m θ T t), fun m => (GaussianFoundations.perm g).continuous.comp (h.4 m),
    fun l p θ => mem_perm e (on_oper 𝒜 (.mul p)).left (h.5 l p θ)⟩

variable [Infinite 𝔸]

theorem const {X : F.Sub ι} (o : On 𝒜.sitesᶜ X) : Z.Taylor 0 (fun _ => X) fun m _ => X.right (Fin m) :=
  ⟨fun _ => (Inside.const o).congr fun _ _ => Z.marked_const (Z.pure_right o), inferInstance, fun _ _ => Z.pure_right o, fun _ => continuous_const,
    fun _ p _ _ => left_mem_right (On.indep_compl (on_oper 𝒜 (.mul p)) o)⟩

theorem inf (h : Z.Taylor b A J) (k : Z.Taylor b' B J') : Z.Taylor (b + b') (fun z => A z ⊓ B z) fun m θ => J m θ ⊓ J' m θ :=
  have := h.2; have := k.2
  ⟨fun φ => ((h.1 φ).inf_and_sup (k.1 φ)).1.congr fun _ _ _ => Z.marked_inf (fun _ => h.3 _ _) fun _ => k.3 _ _, inferInstance, fun m θ => (h.3 m θ).inf (k.3 m θ),
    fun m => (h.4 m).inf (k.4 m), fun l p θ x n => ⟨h.5 l p θ x n.1, k.5 l p θ x n.2⟩⟩

theorem sup (h : Z.Taylor b A J) (k : Z.Taylor b' B J') : Z.Taylor (b + b') (fun z => A z ⊔ B z) fun m θ => J m θ ⊔ J' m θ :=
  have := h.2; have := k.2
  ⟨fun φ => ((h.1 φ).inf_and_sup (k.1 φ)).2.congr fun _ _ => Z.marked_sup (fun _ => h.3 _ _) fun _ => k.3 _ _, inferInstance, fun m θ => (h.3 m θ).sup (k.3 m θ),
    fun m => (h.4 m).sup (k.4 m), fun l p θ x n => by
      obtain ⟨y, a, z, b, rfl⟩ := Lin.Sub.mem_sup.1 n
      exact Lin.Sub.mem_sup.2 ⟨_, h.5 l p θ y a, _, k.5 l p θ z b, (map_add ..).symm⟩⟩

theorem map (f : Mat ι κ) (h : Z.Taylor b A J) : Z.Taylor b (fun z => (A z).map f) fun m θ => (J m θ).map (f.right _) :=
  have := h.2
  ⟨fun φ => ((h.1 φ).map f).congr fun _ _ z => Z.marked_map (fun _ => h.3 _ _) z f, inferInstance, fun m θ => (h.3 m θ).map f,
    fun m => (continuous_map _).comp (h.4 m), by rintro _ _ _ l p θ _ ⟨x, n, rfl⟩; exact ⟨_, h.5 l p θ x n, (Pure.left_comm ..).symm⟩⟩

theorem comap (f : Mat κ ι) (h : Z.Taylor b A J) : Z.Taylor b (fun z => (A z).comap f) fun m θ => (J m θ).comap (f.right _) := by
  have := (((h.map .inr).sup (const (X := Lin.Sub.map .inl ⊤) (by in_class))).inf (const (Class.relOfMat _ (f := f)))).map .fst
  simp only [comap_eq_map, add_zero] at this
  convert this using 3 with m θ
  have e : (J m θ).map (Mat.inr.right _) ⊔ (Lin.Sub.map .inl ⊤).right _ = (J m θ).comap ((.snd : Mat (κ ⊕ ι) ι).right _) := by
    rw [right_map, right_top]
    exact (sup_le (map_le_iff.2 fun x => by simp) (map_le_iff.2 fun x => by simp)).antisymm fun x m =>
      Lin.Sub.mem_sup.2 ⟨_, ⟨_, m, rfl⟩, _, ⟨(Mat.fst.right _).app x, trivial, rfl⟩, by ext ⟨_, _ | _⟩ <;> simp⟩
  rw [e]
  refine le_antisymm (fun x n => Lin.Sub.mem_map.2 ⟨((Mat.pair 1 f).right _).app x, ?_, by simp⟩) (map_le_iff.2 fun x n => ?_)
  · simpa [relOfMat] using n
  · simp only [relOfMat, Lin.Sub.mem_inf, mem_right, Lin.Sub.mem_comap, Mat.sub_app, Mat.comp_app, Mat.pull_app, Lin.Sub.mem_bot, sub_eq_zero] at n
    simpa [n.2] using n.1

end Taylor
end RankTwoForms.Integers.Orbits.Cover
