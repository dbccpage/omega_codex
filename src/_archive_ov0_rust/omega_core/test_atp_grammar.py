import anomalon_core
import json

with open(".autop/autop/textbook/meron_cluster.atp", "r") as f:
    source = f.read()

try:
    print("Lexing...")
    # atp_lex wasn't updated to take source natively, but let's try atp_parse instead
    module = anomalon_core.atp_parse(source)
    print("Parsed successfully!")
    json_result = module.check_boundaries()
    print("Boundary check:", json_result)
except Exception as e:
    print("Error:", e)
