import os
import shutil
import zipfile
import torch
from transformers import AutoModelForCausalLM
from peft import LoraConfig, get_peft_model

print("\n--- SPOOLING THE ZERO-TENSOR NULL ADAPTER ---")

# Determine base model based on what Kaggle expects to mount it on.
model_id = "nvidia/Nemotron-Mini-4B-Instruct"

print(f"Loading Base Manifold: {model_id}...")
# We load it in bfloat16 to speed up initialization.
model = AutoModelForCausalLM.from_pretrained(
    model_id,
    device_map="auto",
    torch_dtype=torch.bfloat16,
    low_cpu_mem_usage=True
)

# 1. We mathematically configure an adapter, but we DO NOT train it.
# In LoRA, the B matrix is initialized to exactly 0. 
# Therefore, an untrained LoRA adapter does absolutely nothing to the model (0 * A = 0).
peft_config = LoraConfig(
    r=16,
    lora_alpha=32,
    target_modules=["q_proj", "v_proj"], 
    lora_dropout=0.0,
    bias="none",
    task_type="CAUSAL_LM",
    init_lora_weights=True  # This guarantees B = 0.
)

print("Forging the untrained LoRA bounds...")
peft_model = get_peft_model(model, peft_config)

# 2. Save the pure zero-tensor adapter to satisfy Kaggle's file structure validator.
output_dir = "./submission"
if os.path.exists(output_dir):
    shutil.rmtree(output_dir)
os.makedirs(output_dir)

print("Writing adapter_config.json and safetensors to disk...")
peft_model.save_pretrained(output_dir)

# 3. Zip the submission exactly as Kaggle expects it.
zip_filename = "submission.zip"
with zipfile.ZipFile(zip_filename, 'w', zipfile.ZIP_DEFLATED) as zipf:
    for root, dirs, files in os.walk(output_dir):
        for file in files:
            file_path = os.path.join(root, file)
            # Kaggle expects the files exactly at the root of the zip, not nested.
            arcname = os.path.relpath(file_path, output_dir)
            zipf.write(file_path, arcname)

print("\n--- NULL ADAPTER PACKAGED. READY FOR KAGGLE UPLOAD. ---")
