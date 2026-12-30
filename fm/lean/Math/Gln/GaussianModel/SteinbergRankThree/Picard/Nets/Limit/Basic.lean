import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Limit.Defs
import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.GroundFieldEmbeddings
import Gln.GaussianModel.MaassForms.RichFields.UltralimitMaps

noncomputable section

namespace SteinbergRankThree.Picard.RescaledFrameLimit

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {𝒰 : Ultrafilter ℕ} {Ω : Lin} [Tensor Ω] [Complete Ω] {P : Type}
  [MulAction 𝔾 P] {S : Surface Ω 𝔾 P} {v : S.Var} (τ : RescaledFrameLimit K 𝒰 v) {ι κ μ α : Type} [Finite ι] [Finite κ] [Finite μ] {R : Set Site}

theorem pos (n) : 0 < τ.t n := one_pos.trans_le (τ.one_le n)

def sub (X : ℕ → K.Sub ι) : Ω.Sub ι := τ.j (ulim 𝒰 X)

section

variable (x y : ℕ → K.Sub ι) (z : ℕ → α → K.Sub ι)

@[simp] theorem const_sub : v.const (τ.sub x) := (τ.hom_emb _).subst (motive := (v.const ·)) (τ.hom.const trivial)

@[simp] theorem sub_top : τ.sub (fun _ => ⊤) = (⊤ : Ω.Sub ι) := by simp [sub]
@[simp] theorem sub_bot : τ.sub (fun _ => ⊥) = (⊥ : Ω.Sub ι) := by simp [sub]
@[simp] theorem sub_inf : τ.sub (fun n => x n ⊓ y n) = τ.sub x ⊓ τ.sub y := by simp [sub]
@[simp] theorem sub_sup : τ.sub (fun n => x n ⊔ y n) = τ.sub x ⊔ τ.sub y := by simp [sub]
@[simp] theorem sub_map (f : Mat ι κ) : τ.sub (fun n => (x n).map f) = (τ.sub x).map f := by simp [sub]
@[simp] theorem sub_comap (f : Mat κ ι) : τ.sub (fun n => (x n).comap f) = (τ.sub x).comap f := by simp [sub]
@[simp] theorem sub_inter [Finite α] : τ.sub (fun n => .inter (z n)) = .inter fun a => τ.sub (z · a) := by simp [sub]

@[simp] theorem sub_finsetInf (s : Finset α) : τ.sub (fun n => s.inf (z n)) = s.inf fun a => τ.sub (z · a) := by
  induction s using Finset.cons_induction <;> simp [*]

@[simp] theorem sub_finsetSup (s : Finset α) : τ.sub (fun n => s.sup (z n)) = s.sup fun a => τ.sub (z · a) := by
  induction s using Finset.cons_induction <;> simp [*]

@[simp] theorem sub_iInf [Fintype α] : τ.sub (fun n => ⨅ a, z n a) = ⨅ a, τ.sub (z · a) := by simp only [← Finset.inf_univ_eq_iInf, sub_finsetInf]
@[simp] theorem sub_iSup [Fintype α] : τ.sub (fun n => ⨆ a, z n a) = ⨆ a, τ.sub (z · a) := by simp only [← Finset.sup_univ_eq_iSup, sub_finsetSup]

theorem tendsto_excess₂ : Tendsto (fun n => exc (x n) (y n)) 𝒰 (𝓝 (exc (τ.sub x) (τ.sub y))) := by simpa [sub] using tendsto_exc_ultralimit 𝒰 x y

variable {x y}

@[gcongr] theorem sub_mono (l : ∀ n, x n ≤ y n) : τ.sub x ≤ τ.sub y := by simpa [sub] using ultralimit_mono₄ (𝒰 := 𝒰) (.of_forall l)

theorem on_sub (o : ∀ n, On R (x n)) : On R (τ.sub x) := τ.j.on (on_ultralimit (.of_forall o))

end

def map (f : ℕ → K.Map ι κ) : Ω.Map ι κ := τ.j.onMap (ultralimitMap 𝒰 f)

section

variable (f f' : ℕ → K.Map ι κ)

@[simp] theorem sub_graph : τ.sub (fun n => (f n).graph) = (τ.map f).graph := by simp [sub, map]
@[simp] theorem sub_image (x : ℕ → _) : τ.sub (fun n => (f n).image (x n)) = (τ.map f).image (τ.sub x) := by simp [sub, map]
@[simp] theorem sub_preimage (x : ℕ → _) : τ.sub (fun n => (f n).preimage (x n)) = (τ.map f).preimage (τ.sub x) := by simp [sub, map]
@[simp] theorem map_ofMat (m : Mat ι κ) : τ.map (fun _ => .ofMat m) = .ofMat m := by simp [map]
@[simp] theorem map_comp (g : ℕ → K.Map κ μ) : τ.map (fun n => (g n).comp (f n)) = (τ.map g).comp (τ.map f) := by simp [map]
@[simp] protected theorem map_zero : τ.map (fun _ => 0) = (0 : Ω.Map ι κ) := by simp [map]

@[simp] theorem map_tuple [Finite α] (f : ℕ → α → K.Map ι κ) : τ.map (fun n => .tuple (f n)) = .tuple fun a => τ.map (f · a) :=
  Lin.Map.graph_injective (by rw [← sub_graph]; simp only [Lin.Map.graph_tuple]; simp)

@[simp] protected theorem map_add : τ.map (fun n => f n + f' n) = τ.map f + τ.map f' := by
  have e {L : Lin} (f g : L.Map ι κ) : f + g = (Lin.Map.ofMat (.pull (true, ·) + .pull (false, ·))).comp (.tuple (cond · f g)) := by ext; simp
  simp only [e, map_comp, map_ofMat, map_tuple]; congr! with b; cases b <;> rfl

@[simp] protected theorem map_sum (s : Finset α) (f : ℕ → α → K.Map ι κ) : τ.map (fun n => ∑ a ∈ s, f n a) = ∑ a ∈ s, τ.map (f · a) := by
  induction s using Finset.cons_induction <;> simp [*]

@[simp] protected theorem map_zsmul (c : ℤ) : τ.map (fun n => c • f n) = c • τ.map f := by simp only [Lin.Map.zsmul_eq, map_comp, map_ofMat]

@[simp] theorem const_map : v.const (τ.map f).graph := τ.sub_graph f ▸ τ.const_sub _

variable {f f'}

theorem on_map (o : ∀ n, On R (f n).graph) : On R (τ.map f).graph := τ.sub_graph f ▸ τ.on_sub o

theorem map_mem {x y : ℕ → _} (l : ∀ n, (f n).image (x n) ≤ y n) {z} (m : z ∈ τ.sub x) : τ.map f z ∈ τ.sub y :=
  τ.sub_mono l (τ.sub_image f x ▸ Lin.Map.mem_image.2 ⟨z, m, rfl⟩)

theorem map_congr {x : ℕ → K.Sub ι} (e : ∀ n, ∀ z ∈ x n, f n z = f' n z) {z} (m : z ∈ τ.sub x) : τ.map f z = τ.map f' z := by
  have := τ.map_mem (f := fun n => f n + (-1 : ℤ) • f' n) (y := fun _ => ⊥) (fun n _ k => by
    obtain ⟨z, m, rfl⟩ := Lin.Map.mem_image.1 k; simp [e n z m]) m
  rw [τ.map_add, τ.map_zsmul] at this; simpa [add_neg_eq_zero]

end

def Lim (T : ℕ → Frame K 𝔾 Lam.Point) (U : Frame Ω 𝔾 P) : Prop := (∀ n, T n ∈ Lam.frames K) ∧ ∃ V, Frame.IsLim τ.t T V ∧ τ.hom.frame V = U

variable {T T' : ℕ → Frame K 𝔾 Lam.Point} {U U' : Frame Ω 𝔾 P}

theorem exists_lim (m : U ∈ v.frames) : ∃ T, τ.Lim T U := by
  obtain ⟨V, m, e⟩ := τ.onto m
  rw [τ.frames_eq, τ.lam] at m
  exact m.imp fun _ h => ⟨h.1, V, h.2, e⟩

theorem mem_of_isLim {V} (m : ∀ n, T n ∈ Lam.frames K) (h : Frame.IsLim τ.t T V) : V ∈ τ.S₁.ground.frames := τ.frames_eq.ge ⟨T, τ.lam ▸ m, h⟩

theorem exists_frame {w u : ℝ} (m : ∀ n, T n ∈ Lam.frames K) (e : ∀ n, (T n).width = τ.t n * w) (k : ∀ n, (T n).unit * τ.t n ^ 2 = u) (c : R.Countable)
    (s : ∀ n, (T n).sites ⊆ R) : ∃ U, τ.Lim T U ∧ U.sites = R := by
  have p : 0 < w := pos_of_mul_pos_right (e 0 ▸ (T 0).width_pos) (τ.pos 0).le
  have q : 0 < u := k 0 ▸ mul_pos (T 0).unit_pos (pow_pos (τ.pos 0) 2)
  obtain ⟨V, h, -, r⟩ := Frame.exists_isLim 𝒰 p e c s (r := u * w ^ 2) (by positivity) (.of_forall fun n => by rw [(T n).rk_space, e, ← k n, mul_pow, mul_assoc])
  exact ⟨_, ⟨m, V, h, rfl⟩, (τ.hom.sites_eq (τ.mem_of_isLim m h)).trans r⟩

namespace Lim

variable {τ} (h : τ.Lim T U) (h' : τ.Lim T' U')

include h

theorem mem : U ∈ v.frames := let ⟨m, _, h, e⟩ := h; e ▸ τ.hom.mem (τ.mem_of_isLim m h)

theorem width (n) : (T n).width = τ.t n * U.width := let ⟨m, _, h, e⟩ := h; by simp [← e, τ.hom.width_eq (τ.mem_of_isLim m h), h.width]

theorem sites (n) : (T n).sites ⊆ U.sites := let ⟨m, _, h, e⟩ := h; by simp [← e, τ.hom.sites_eq (τ.mem_of_isLim m h), h.sites]

theorem space : τ.sub (fun n => (T n).space) = U.space :=
  let ⟨m, _, h, e⟩ := h; by rw [← e, ← τ.hom.map_space (τ.mem_of_isLim m h), τ.hom_emb, h.space, sub]

theorem tendsto_unit : Tendsto (fun n => (T n).unit * τ.t n ^ 2) 𝒰 (𝓝 U.unit) :=
  let ⟨m, _, h, e⟩ := h; by simpa [← τ.hom.unit_eq (τ.mem_of_isLim m h), e] using h.tendsto_unit

include h'

theorem disjoint (d : Disjoint U.sites U'.sites) (n) : Disjoint (T n).sites (T' n).sites := d.mono (h.sites n) (h'.sites n)

theorem D (d : Disjoint U.sites U'.sites) {ψ : Profile 𝔾} (s : tsupport ψ ⊆ τ.S₀.nhd) (w : τ.S₀.bound * ψ.peak ≤ U.width)
    (w' : τ.S₀.bound * ψ.peak ≤ U'.width) : τ.sub (fun n => (T n).D (T' n) (τ.t n • ψ)) = U.D U' ψ := by
  obtain ⟨m, V, h, rfl⟩ := h; obtain ⟨m', V', h', rfl⟩ := h'
  have a := τ.mem_of_isLim m h; have b := τ.mem_of_isLim m' h'
  simp only [τ.hom.disjoint a b, τ.hom.width_eq a, τ.hom.width_eq b, Scaling.one_scale, one_mul] at d w w'
  rw [sub, ← τ.boxed.D_eq h h' d (fun n => h.fits (τ.lam.ge (m n)) s w) (fun n => h'.fits (τ.lam.ge (m' n)) s w'), ← τ.hom_emb,
    τ.hom.map_D a b d ⟨a, τ.nhd_eq ▸ s, τ.bound_eq ▸ w⟩ ⟨b, τ.nhd_eq ▸ s, τ.bound_eq ▸ w'⟩, Scaling.one_app]

end Lim

end SteinbergRankThree.Picard.RescaledFrameLimit
