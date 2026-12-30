import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Flat.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Multiples

noncomputable section
namespace FormsAsCovers.Summit.Model.Over
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Matrix MulOpposite

variable {P α : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {M : ℕ × ℕ × ℕ → Y.Mod H} {a v : Deg H} [Fintype α]

local notation "𝐡" => Tests.Space.polar H

namespace Flat
variable (L : Flat M)

theorem lim_smul (c : _ → Y.C) (v : ∀ q, (M q).obj a) : L.lim a (fun q => op (c q) • v q) = op (mk₃ c) • L.lim a v :=
  Subtype.ext (funext fun j => .trans (congrArg mk₃ (funext fun q => congrFun (map_smul (L.ι q a) (op (c q)) (v q)) j)) (map_mul mk₃ (fun q => L.ι q a (v q) j) c))

theorem lim_surjective : Function.Surjective (L.lim a) := fun w => by
  obtain ⟨δ⟩ : Nonempty Tiny := inferInstance
  choose x e using fun j => mk₃_surjective (w.1 j)
  choose p l v k using fun q => Global.Charts.mem_cl_iff.1 (Rk.le_closure_iff.2 ((L.of q).shows a).dense ⟨(x · q), rfl⟩) _ (δ.2.1 q)
  have one : mk₃ p = 1 := ((mk₃_eq_iff (a := 1)).2 (squeeze_zero (fun _ => norm_nonneg _) (fun q => (l q).le) δ.2.2)).symm.trans (map_one _)
  have fix : L.limit.act a a 1 *ᵥ w.1 = w.1 := (L.limit.of_module.shows a).fix w
  refine ⟨v, Subtype.ext (.trans ?_ fix)⟩
  refine .trans ?_ (congrArg₂ (· *ᵥ ·) ((L.act_seq (s := 1) fun _ => Y.all.one_mem_sub a).symm.trans (congrArg _ (map_one Y.seq))) (funext e))
  refine .trans (funext fun j => ?_) (limitMatrix_mulVec₂ _ fun q j => x j q).symm
  exact (congrArg mk₃ (funext fun q => congrFun (k q) j)).trans ((map_mul mk₃ (fun q => ((L.term q).act a a 1 *ᵥ (x · q)) j) p).trans (by rw [one, _root_.mul_one]; rfl))

theorem tendsto_span (v : α → ∀ q, (M q).obj a) :
    Tendsto (fun q => Rk (.span Y.Cᵐᵒᵖ (.range (v · q))) ⊥) tripleUltrafilter (𝓝 (Rk (.span Y.flat.Cᵐᵒᵖ (.range fun i => L.lim a (v i))) ⊥)) := by
  have key {K N : Type} [OpField K] [AddCommGroup N] [Module Kᵐᵒᵖ N] {n} {ι : N →ₗ[Kᵐᵒᵖ] Fin n → K} (z : Rk ι.ker ⊥ = 0) (v : α → N) :
      Rk (.span Kᵐᵒᵖ (.range v)) ⊥ = .ofReal (Mx.rk (.of fun j i => ι (v i) j)) := by
    rw [← Rk.map_add_ker ι, le_zero_iff.1 ((Rk.mono_left inf_le_right).trans z.le), add_zero, ← Mx.Rk_img, Submodule.map_span, ← Set.range_comp]
    congr 1; ext x
    rw [Submodule.mem_span_range_iff_exists_fun, op_surjective.comp_left.exists, Mx.mem_img]
    exact exists_congr fun c => Eq.congr_left (by ext; simp [mulVec, dotProduct])
  rw [key (N := L.mod.obj a) (L.limit.of_module.shows a).ker]
  exact (ENNReal.tendsto_ofReal (tendsto_limitMatrix fun q => .of fun j i => L.ι q a (v i q) j)).congr fun q => (key ((L.of q).shows a).ker _).symm

theorem lim_eq_zero {v} : L.lim a v = 0 ↔ Tendsto (fun q => Rk (Y.Cᵐᵒᵖ ∙ v q) ⊥) tripleUltrafilter (𝓝 0) := by
  have := L.tendsto_span fun _ : Unit => v
  simp only [Set.range_const] at this
  exact ⟨fun z => by simpa [z] using this, fun z => saturated_bot (tendsto_nhds_unique this z) (Submodule.mem_span_singleton_self _)⟩

theorem thick (big : X.IsBig H) (h : AreUniformlyThick tripleUltrafilter M) (o : ∀ q, ∀ a : Deg H, IsConvex a.1 → IsOver (M q) a) (reg : IsRegular L.mod) (ε : ℝ) (p : 0 < ε) :
    ∃ θ > (0 : ℝ), Kernels L.mod 𝐡 (θ • 𝐡) ε := by
  obtain ⟨δ, z, k⟩ := h (𝐡 + 𝐡) (ε / (d + 1)) (by positivity)
  obtain ⟨θ, q, x, y⟩ : ∃ θ > 0, θ + θ ≤ δ ∧ θ + θ ≤ 1 := ⟨min δ 1 / 2, by positivity, by simp⟩
  have c : IsConvex (lower (𝐡 + 𝐡) (θ + θ)).1 := isConvex_add (a := 𝐡) H.2 (sub_nonneg.2 y) (by module)
  refine ⟨θ, q, (Kernels.lower (L.kernels (v := θ • 𝐡) big (o · _ c) q (Divisors.smul_mem q.le H.2) (r := ε / (d + 1)) (k.mono fun i k s m u => ?_)) reg (L.isOver (o · 𝐡 H.2)).finite
    (L.isOver (o · _ c)).finite H.2 (isConvex_add (a := 0) (zero_mem (convex P).Convex) (sub_nonneg.2 y) (by module))).mono (le_of_eq (by field_simp))⟩
  rw [← add_smul] at m ⊢
  have := k (θ + θ) ⟨add_pos q q, x⟩ s m (by linarith [isUnit_iff_rank.1 (u.map Y.fn)])
  rw [loss_eq (L.finite _ _) (L.finite _ _)] at this
  rw [sub_add_cancel]
  linarith [reach_le_right (a := lower (𝐡 + 𝐡) (θ + θ)) (s := s) (L.finite i (𝐡 + 𝐡))]

end Flat

theorem exists_limit_sheaf (big : X.IsBig H) (bound : ∀ a, ∃ n : ℕ, ∀ q, elen ((M q).obj a) ≤ n) (thick : AreUniformlyThick tripleUltrafilter M)
    (o : ∀ q, ∀ a : Deg H, IsConvex a.1 → IsOver (M q) a) (reg : ∀ g : Deg H, IsConvex g.1 → Tendsto (fun q => fault (M q) g) tripleUltrafilter (𝓝 0)) :
    ∃ E : Y.flat.Sheaf H, (∀ a : Deg H, IsConvex a.1 → Tendsto (fun q => dim (M q) a) tripleUltrafilter (𝓝 (E.size a))) ∧
      (∀ D ≥ 0, (∀ a b : Deg H, a.1 + D ≤ b.1 → Tendsto (fun q => reach (M q) a b 1) tripleUltrafilter (𝓝 0)) → Kills E.M D) ∧
      ∀ a v : Deg H, IsConvex a.1 → IsConvex v.1 → ∀ r, ∀ δ > (0 : ℝ), (∀ᶠ q in tripleUltrafilter, Kernels (M q) a (v + δ • 𝐡) r) → Kernels E.M a v r := by
  obtain ⟨L⟩ := nonempty_flat big bound thick
  obtain ⟨E, f, onto, same⟩ := (L.isRegular reg).exists_sheaf (fun a c => L.isOver (o · a c)) (L.thick big thick o (L.isRegular reg))
  have size {a : Deg H} (c : IsConvex a.1) : dim E.M a = dim L.mod a := by simpa only [reach_one] using (same a c).2 a c 1
  refine ⟨E, fun a c => (L.tendsto_dim a).trans_eq (congrArg _ (size c).symm), fun D p h => (L.kills p h).quot E.plain f onto, fun a v x y r δ p h s m u => ?_⟩
  rw [size x, (same a x).2 (a + v) (Divisors.add_mem x y)]; exact L.kernels big (o · a x) p y h s m u

theorem Sheaf.exists_flat (E : Y.Sheaf H) (big : X.IsBig H) : ∃ (N : Y.Mod H) (f : E.M ⟶ N) (L : Flat fun _ => N), AreUniformlyThick tripleUltrafilter.1 (fun _ => N) ∧ IsRegular L.mod ∧
    ∀ a : Deg H, IsConvex a.1 → IsIso (f.app a) ∧ IsOver N a := by
  obtain ⟨N, f, iso, fin, thick⟩ := E.exists_saturated tripleUltrafilter.1
  obtain ⟨L⟩ := nonempty_flat big (fun a => (ENNReal.exists_nat_gt (fin a)).imp fun _ l _ => l.le) thick
  exact ⟨N, f, L, thick, L.isRegular fun g c => (isExactAt_of_good H.2 (E.regular.of_iso f iso) c).fault fin ▸ tendsto_const_nhds,
    fun a c => ⟨iso a c, (E.plain.isOver a).of_iso f (iso a c)⟩⟩

end FormsAsCovers.Summit.Model.Over
